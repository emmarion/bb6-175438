From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e252_amount lin3e252_range lin3e92_crossz lin3e40_w4 lin3e41_fin lin3e39_inst.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fourth_class ka u : (3<=ka)%nat ->
 (mZ (ka+9) | vL lam3 (kap3K ka) u) ->
 budget4 ka u mod mZ (ka+9)=c4h ka.
Proof.
 intros K H.
 pose proof (hres4_T ka K) as E.
 pose proof (mZ_pos (ka+9)) as M.
 apply Z.mod_divide in E;[|lia].
 apply div_mod_eq;[exact M| |unfold c4h;apply Z.mod_mod;lia].
 apply (Gauss _ (lamT 2-1)).
 2:{ unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
   apply Zgcd_1_rel_prime. vm_compute. reflexivity. }
 - replace ((lamT 2-1)*(budget4 ka u-c4h ka)) with
    (vL (lamT 2) (kapT ka 2) (budget4 ka u)-(kapT ka 2+(lamT 2-1)*c4h ka))
      by (unfold vL;generalize (kapT ka 2),(budget4 ka u),(c4h ka),(lamT 2);intros;ring).
   apply Z.divide_sub_r;[|exact E]. rewrite (fourth_factor ka u K).
   apply Z.divide_mul_r. exact H.
Qed.
Definition allows4 ka r :=
 First (ka+9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) r [] /\
 capS (lamT 2) (kapT ka 2) (M4K ka) r [].
Theorem guard4 ka u : (3<=ka)%nat -> tiny4 ka u ->
 (mZ (ka+9) | vL lam3 (kap3K ka) u) -> allows4 ka (budget4 ka u).
Proof.
 intros K H E. destruct (fourth_range ka u K H) as ((B & D) & V).
 split;[exact (conj (fourth_class ka _ K E) (conj B V))|].
 unfold capS. cbn [length]. change (Z.of_nat 0) with 0.
 rewrite !Z.pow_0_r,!Z.mul_1_l. apply (vL_mono' _ (lamT_ge 2)). exact D.
Qed.
