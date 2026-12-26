From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_lvl lin3e259_index lin3e263_age lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e290_peak lin3e302_test lin3e27_geo lin3e303_number lin3e303_exact lin3e304_drift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition threshold ka i :=
 let P:=PL ka (S i) in
 let M:=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z in
 vL (lamT i) (kapT ka i) (M+1).
Definition row_check ka A b i n J V :=
 drift (lamT i) (threshold ka i) V (marks A b i n) (J*4^n).
Lemma more_markers A b i n t :
 0<t ->
 countAt (row_mode A b i) (row_date b i n+(4*t-1))=marks A b i n+2*t.
Proof.
 intro H. unfold row_date,marks. rewrite (Nat.pow_succ_r' 4 n).
 pose proof (Nat.pow_nonzero 4 n ltac:(lia)).
 destruct i as [|[|i]];cbn [row_mode countAt];try unfold markerAt.
 - replace (16*b+4*4^n+(4*t-1)+1) with ((8*b+2*4^n+2*t)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (4*b+4*4^n+(4*t-1)+1) with ((2*b+2*4^n+2*t)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
 - replace (0+4*4^n+(4*t-1)-1) with ((2*4^n-1+2*t)*2) by lia.
   rewrite Nat.div_mul by lia. reflexivity.
Qed.
Local Opaque dlam dP dM dkap lamT kapT PL vL drift.
Theorem many_turns ka A b i n J d r :
 0<J -> LvD d -> numeric_row ka i d ->
 (fits_at d (row_mode A b i) (row_date b i n) r (J*4^S n) <->
   row_check ka A b i n J (vL (dlam d) (dkap d) r)).
Proof.
 intros H D (P & L & K & M).
 assert (T:0<J*4^n) by (apply Nat.mul_pos_pos;[exact H|pose proof (Nat.pow_nonzero 4 n ltac:(lia));lia]).
 rewrite weight_criterion by exact D. unfold weight_ok,row_check,threshold.
 replace (J*4^S n) with (4*(J*4^n)) by (rewrite Nat.pow_succ_r';ring).
 rewrite more_markers by assumption.
 rewrite four_turns by (try exact (proj1 (proj2 D));lia).
 rewrite M,P,L,K. split;[intro B;apply B;lia|auto].
Qed.
