From L3 Require lin3e17_abs lin3e28_merge lin3e772_res lin3e774_clock lin3e774_land lin3e774_ready lin3e774_residue lin3e775_fit lin3e775_short lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e17_abs.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e775_short lin3e775_fit.
Local Open Scope Z_scope.
Definition shiftable p h x r :=
 (2<=h /\ h<r<=S p)%nat /\ digits p h x /\
 (0<=x -> good p h x) /\ good p h (x+scale (S r)).
Lemma land_narrow p h x t n M T :
 digits p h x -> (0<=x -> good p h x) ->
 clock p x t n T -> (2<=M<=S p+t)%nat -> 0<=T<scale (S M) ->
 exists W, Land M T W.
Proof.
 intros Dig Good C Bound [D U].
 assert (X:0<=x).
 { destruct C as [_ [_ R]]. destruct t.
   - change (T=x) in R. lia.
   - destruct R as (m & P & V).
     pose proof (scale_pos (S n)). rewrite (scaleS (S n)) in V.
     destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia. }
 destruct (Good X) as [_ [_ [A _]]].
 pose proof (clock_left p h _ _ _ _ Dig C D) as J.
 destruct C as [P [Def R]].
 set (W:=(S p+t)%nat) in *.
 assert (V:T<scale (S W)).
 { assert (scale (S M)<=scale (S W)) by (unfold scale;apply Z.pow_le_mono_r;lia). lia. }
 assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) W)).
 { unfold W. destruct t as [|t].
   - change (T=x) in R. rewrite R,Nat.add_0_r. exact (conj (proj1 (proj2 (proj2 (proj2 A))))
       (proj1 (proj2 (proj2 (proj2 (proj2 A)))))).
   - destruct R as (m & L & Y).
     exact (ready_later p h (S t) n _ (Z.to_N T) _ (Z.to_N m) A ltac:(lia) ltac:(lia)
       (pre_stage _ _ _ _ _ _ _ P eq_refl X D V L Y)). }
 assert (H:(Z.to_N T<4^N.of_nat (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
 pose proof (landF_gen _ _ (proj1 F) H (short_word W M _ (proj2 Bound) (proj2 F))) as O.
 rewrite Z2N.id in O by lia. eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Lemma lower_narrow p h x r t n M T :
 shiftable p h x r -> clock p x t n T -> M=(r+t)%nat -> (h<=n)%nat ->
 8*scale n<=15*(T+scale (S M)) -> T<0 ->
 0<=T+scale (S M) /\ complete h n M (Z.to_N (T+scale (S M))).
Proof.
 intros [Size [_ [_ Good]]] [P [_ R]] E L B Neg.
 split;[pose proof (scale_pos n);lia|].
 destruct t as [|t].
 - change (T=x) in R. replace n with p in * by lia. replace M with r in * by lia.
   subst T. exact (narrow_first p h _ r Good ltac:(lia) B ltac:(lia)).
 - destruct R as (m & J & V).
   refine (narrow_later p h _ (S t) n M _ m Good P ltac:(lia) L ltac:(lia) B ltac:(lia) J _).
   assert (D:scale (S M)=scale (S t)*scale (S r)).
   { rewrite <-scale_add. f_equal. lia. }
   rewrite D. nia.
Qed.
