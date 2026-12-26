From L3 Require lin3e38_lvl lin3e40_w4 lin3e772_index lin3e774_residue lin3e775_clock lin3e775_fit lin3e775_seed lin3e775_short lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e772_index lin3e40_w4 lin3e38_lvl lin3e775_seed lin3e775_clock lin3e775_short lin3e775_fit.
Local Open Scope Z_scope.
Definition firstBand p x := 15*chargeAt p x<=412*scale p.
Theorem child_room k x n T v :
 let P:=PL k 3 in let h:=(k+9)%nat in let t:=(P-n)%nat in let q:=(P+t)%nat in
 (3<=k)%nat -> x mod mZ h=c4h k -> firstBand P x ->
 stopped P h (lowStart P x) n T v ->
 8*scale n<=15*(T+scale (S q)) /\ complete h n q (Z.to_N (T+scale (S q))).
Proof.
 intros P h t q K R Band Stop.
 destruct Stop as (L & Left & C & Neg & Bound & Rest). fold t q in C,Bound,Rest.
 destruct (seed_shift k x 28 K R) as [D Good]. fold P h in D,Good.
 pose proof (scale_pos P) as X. unfold firstBand in Band.
 specialize (Good ltac:(lia)).
 pose proof (proj1 D) as Big. unfold marginSize in Neg.
 assert (F:T+scale (S q)<scale (S q)) by lia.
 destruct C as (E & _ & A).
 destruct (Nat.eq_dec t O) as [Z|B].
 - rewrite Z in A. change (T=lowStart P x) in A.
   assert (U:q=P) by (unfold q;lia).
   assert (Y:n=P) by lia. rewrite U in F. rewrite U,Y.
   replace (T+scale (S P)) with (28*scale P-chargeAt P x) in F |- *
      by (rewrite scaleS;unfold lowStart in A;lia).
   split;[lia|]. exact (narrow_first P h _ P Good ltac:(lia) ltac:(lia) F).
 - specialize (Bound B).
   assert (J:scale (S (S (S n)))<=scale (S q)) by (unfold scale;apply Z.pow_le_mono_r;unfold q;lia).
   rewrite (scaleS (S (S n))), (scaleS (S n)), (scaleS n) in J.
   pose proof (scale_pos n). rewrite scaleS in Bound.
   assert (Enough:8*scale n<=15*(T+scale (S q))) by lia. split;[exact Enough|].
   rewrite (proj2 (Nat.eqb_neq _ _) B) in A. destruct A as (m & M & V).
   refine (narrow_later P h _ t n q _ m Good E ltac:(lia) ltac:(lia)
     ltac:(unfold q;lia) Enough F M _).
   assert (W:scale (S q)=scale t*scale (S P)) by (rewrite <-scale_add;f_equal;unfold q;lia).
   rewrite W,(scaleS P). unfold lowStart in V. nia.
Qed.
