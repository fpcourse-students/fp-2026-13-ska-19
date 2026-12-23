-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad.Except (MonadError, throwError)
import Data.Bifunctor (bimap)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Syntax
import Types
import MetaUtils (todo)


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.

equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam name body -> do
    a <- fresh
    b <- fresh
    let env' = Env (Map.insert name a types)
    bodyEqs <- equations env' body b
    pure ((expected, a :-> b) : bodyEqs)
  App fun arg -> do
    p <- fresh
    funEqs <- equations env fun (p :-> expected)
    argEqs <- equations env arg p
    pure (funEqs ++ argEqs)
  If cond yes no -> do
    condEqs <- equations env cond TBool
    yesEqs  <- equations env yes expected
    noEqs   <- equations env no expected
    pure (condEqs ++ yesEqs ++ noEqs)


-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.

unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify left right = case (left, right) of
  (TInt, TInt) -> pure mempty
  (TBool, TBool) -> pure mempty
  (TVar name, ty) -> bind name ty
  (ty, TVar name) -> bind name ty
  (a1 :-> a2, b1 :-> b2) -> do
    s1 <- unify a1 b1
    s2 <- unify (appSubstTy s1 a2) (appSubstTy s1 b2)
    pure (s2 <> s1)
  _ -> throwError "типы не унифицируются"
  where
    bind name ty
      | TVar name == ty = pure mempty
      | name `Set.member` freeTVars ty = throwError "переменная входит в тип"
      | otherwise = pure (substTyOf [(name, ty)])


-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.

solve :: MonadError String m => [Equation] -> m SubstTy
solve [] = pure mempty
solve ((left, right) : eqs) = do
  s <- unify left right
  rest <- solve (map (bimap (appSubstTy s) (appSubstTy s)) eqs)
  pure (rest <> s)

-- 1.4. Главный тип замкнутого терма.
--
-- Найдите главный тип замкнутого терма, применив решение системы ограничений
-- к типу корня. Если у терма нет типа, верните ошибку.

inferClosed :: Expr -> Either String Ty
inferClosed term = runInfer do
  r <- fresh
  eqs <- equations (envOf []) term r
  subst <- solve eqs
  pure (appSubstTy subst r)
