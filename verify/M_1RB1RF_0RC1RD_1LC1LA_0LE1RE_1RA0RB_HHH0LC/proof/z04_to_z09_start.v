(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c1_to_c4_cchild c1_to_e25_sim c1_to_z09_cross d0_to_e12_ret d40_to_r20_jumpc e17_to_e19_step
 e19_to_e21_chk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3z04_lean.
Import lin3k_phi lin3b2_rle lin3s3_ret lin3s7_blk lin3s14_ltape lin3s11_tape lin3e13_turn lin3e19_land lin3e19_can lin3e21_pass.
Fixpoint valG (w : list ps) : N * N := match w with [] => (0, 1) | x :: v => let '(a, m) := valG v in (offp x m + a, 4 * m + 1) end.
Definition chunkG (P : nat) (C s g : N) : list run :=
  let Y := C - g in
  let w := lin3c7_cross.lowWL Y P in
  let h := hOf P Y in
  stackN (map N.of_nat (chK (chW (N.to_nat h) w))) ++ [(S0, 2); (S1, (3 + (3 * (s - (fst (valG w) + offO P h)) + 2))%N)].
Fixpoint chunksG (P : nat) (C s d g : N) (cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkG P C s g ++ chunksG P C s d (16 * g + d) c L end.
Fixpoint dstkG (Ms : list N) : list N := match Ms with [] => [] | m :: Ms' => dstkG Ms' ++ [2; 3 + m] end.
Definition x4G (P cnt : nat) (cn s d g gd : N) (L : list run) (X : list run) (Z : list titem) : lscfg :=
  (((C, stackN (dstkG (lin3c1_cfast.MdeathN2 P 2)) ++ chunksG P cn s d g cnt L, S1,
     (S0, 8) :: (S1, 6) :: (S0, 1) :: (S1, 7) :: (S0, gd) :: X), Z), []).
End lin3z04_lean.

Module lin3z09_start.
Import Lia Individual62 lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3s7_blk lin3s14_ltape lin3s11_tape lin3e13_turn lin3e19_land lin3e19_can
 lin3e21_pass lin3z04_lean List Arith NArith ZArith Bool ListNotations.
Local Open Scope N_scope.
Lemma valG_eq w : valG w = (valW w, LpN (length w)).
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [valG valW length LpN]. rewrite IH. reflexivity. Qed.
Definition valY (P : nat) (Y : N) (w : list ps) : N := (N.land Y (N.ones (2 * N.of_nat (S P))) - N.land Y 3 + sD w) / 3.
Lemma valY_eq P Y : valY P Y (lin3c7_cross.lowWL Y P) = valW (lin3c7_cross.lowWL Y P).
Proof.
  unfold valY. rewrite lin3c7_cross.lowWL_eq, N.land_ones. change 3 with (N.ones 2) at 1. rewrite N.land_ones. change (2 ^ 2) with 4.
  rewrite N.pow_mul_r. change (2 ^ 2) with 4. rewrite <- (lin3r20_jumpc.Tv_lowW Y P), N.add_sub, <- T_rel, N.mul_comm. apply N.div_mul. discriminate.
Qed.
Fixpoint pushD (D : list nat) (acc : list run) : list run :=
  match D with [] => acc | d :: D' => pushD D' ((S0, 1) :: (S1, N.of_nat (d + 2)) :: acc) end.
Lemma pushD_eq D : forall acc, pushD D acc = stackN (map N.of_nat (stk D)) ++ acc.
Proof.
  unfold stk. induction D as [|d D IH]; intro acc; [reflexivity|]. cbn [pushD map rev]. rewrite IH, map_app, stackN_app, <- app_assoc. reflexivity.
Qed.
Definition hY (P : nat) (Y : N) : N := 1 - N.shiftr Y (2 * N.of_nat (S P)).
Lemma hY_eq P Y : hY P Y = hOf P Y.
Proof. unfold hY, hOf. rewrite N.shiftr_div_pow2, N.pow_mul_r. reflexivity. Qed.
Definition chunkY (P : nat) (C s g : N) (R : list run) : list run :=
  let Y := C - g in
  let w := lin3c7_cross.lowWL Y P in
  let h := hY P Y in
  pushD (chD (chW (N.to_nat h) w)) ((S0, 2) :: (S1, (3 + (3 * (s - (valY P Y w + offO P h)) + 2))) :: R).
Lemma chunkY_eq P C s g R : chunkY P C s g R = chunkG P C s g ++ R.
Proof.
  unfold chunkY, chunkG. cbv zeta. rewrite hY_eq, pushD_eq, valG_eq, valY_eq, <- app_assoc. reflexivity.
Qed.
Fixpoint chunksY (P : nat) (C s d g : N) (cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkY P C s g (chunksY P C s d (16 * g + d) c L) end.
Lemma chunksY_eq P C s d L cnt : forall g, chunksY P C s d g cnt L = chunksG P C s d g cnt L.
Proof. induction cnt as [|c IH]; intro g; [reflexivity|]. cbn [chunksY chunksG]. rewrite IH. apply chunkY_eq. Qed.
Definition x4Y (P cnt : nat) (cn s d g gd : N) (L X : list run) (Z : list titem) : lscfg :=
  (((C, stackN (dstkG (lin3c1_cfast.MdeathN2 P 2)) ++ chunksY P cn s d g cnt L, S1,
     (S0, 8) :: (S1, 6) :: (S0, 1) :: (S1, 7) :: (S0, gd) :: X), Z), []).
Theorem x4Y_eq P cnt cn s d g gd L X Z : x4Y P cnt cn s d g gd L X Z = x4G P cnt cn s d g gd L X Z.
Proof. unfold x4Y, x4G. rewrite chunksY_eq. reflexivity. Qed.
End lin3z09_start.
