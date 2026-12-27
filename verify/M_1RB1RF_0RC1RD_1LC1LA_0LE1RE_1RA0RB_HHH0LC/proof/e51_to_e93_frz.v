(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure c3_to_d28_climb d28_to_d44_partial e12_to_e17_bval e48_to_e88_norm e54_to_zg_touch e82_to_e90_run
 e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e51_sweepv.
Import lin3d25_train lin3d28_dd lin3e50_btrain lin3e51_wakef.
Local Open Scope N_scope.
Inductive sobj := OA (gs : list N) (g : N) | OB (p : nat) (g2 : N) | OT (hs : list N) (g : N).
Fixpoint objsV (os : list sobj) (rr : side) : side :=
  match os with
  | [] => rr
  | OA gs g :: t => trainR (map N.to_nat gs) (Dd *> [S0]^^(N.to_nat g) *> objsV t rr)
  | OB p g2 :: t => fzB p ([S0]^^(N.to_nat g2) *> objsV t rr)
  | OT hs g :: t => trainR (map N.to_nat hs) (Db *> [S0]^^(N.to_nat g) *> objsV t rr)
  end.
End lin3e51_sweepv.

Module lin3e93_frz.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word
 lin3e88_dec lin3e51_wake lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3zg_touch.
Definition fbehind (p g : nat) (r : side) : side := trainR (dts p) (Db *> [S0]^^g *> r).
Section Frz.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Definition mf (q : nat) : nat := 2 * (2 * q + 1) * (q + 1) + 4 * q * q + 4 * q + 8.
Theorem frozen_tE_g1_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 14 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^1 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (touchE_hd 1 _ _ _ ltac:(lia) (touch_wakes 1 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) h X). Qed.
Theorem frozen_tE_g1_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^1 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (touchE_nil 1 _ _ _ ltac:(lia) (touch_wakes 1 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) X). Qed.
Theorem frozen_tE_g3_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (touchE_hd 3 _ _ _ ltac:(lia) (touch_wakes 3 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) h X). Qed.
Theorem frozen_tE_g3_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 6 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 3) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (touchE_nil 3 _ _ _ ltac:(lia) (touch_wakes 3 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) X). Qed.
End Frz.
End lin3e93_frz.
