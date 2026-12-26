From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e332_fast lin3e332_schedule lin3e451_plan lin3e332_append lin3e457_open lin3e458_defs.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition begins (xs:list (nat*option nat)) :=
 match xs with (m,None)::_=>Nat.eqb m 1739 | _=>false end.
Lemma starts6 : begins six_plan=true.
Proof. rewrite six_plan_lit. vm_cast_no_check (eq_refl true). Qed.
Local Opaque six_plan.
Lemma six_head : six_plan=(1739,None)::tl six_plan.
Proof.
 pose proof starts6 as S. destruct six_plan as [|[m [k|]] ms];try discriminate.
 apply Nat.eqb_eq in S. rewrite S. reflexivity.
Qed.
Lemma first_gaps ka i t G :
 GsT ka i t G=map (send ka i) (seq 2 t) ++ [G].
Proof. unfold GsT,send. f_equal. apply map_ext. intro j. now rewrite quick_eq. Qed.
Lemma six_lead : GsT 6 7842 4 frontGap=ahead.
Proof.
 unfold frontGap. rewrite first_gaps,reset_G by (rewrite six_head;discriminate).
 reflexivity.
Qed.
Definition pending6 G := [send 6 6974 1742;send 6 6974 1743;G].
Lemma split_first ka i n m G ms i' n' j e :
 ms=(m,None)::tl ms -> i+2=i' -> m+1=n' -> m+3=j -> n-S m=2 -> S j=e ->
 trlO ka i n G [] ms=
 schedule ka i' n' (L6K ka) [] (tl ms) ++
 [OFull (Z.to_N ((14-quick ka i' j)/3),[send ka i j;send ka i e;G])].
Proof.
 intros H A B C D E. rewrite schedule_ok. rewrite H at 1.
 cbn [trlO]. rewrite A,B,<- (postpend ka (tl ms) i' n' (L6K ka) []).
 rewrite <- long_ok. unfold long_unit. rewrite A,C,D. cbn [seq map app]. now rewrite E.
Qed.
Lemma remaining6 G :
 trlO 6 6974 1742 G [] six_plan=named_walk++[OFull (last_gap,pending6 G)].
Proof.
 unfold named_walk,last_gap,pending6.
 exact (split_first 6 6974 1742 1739 G six_plan 6976 1740 1742 1743 six_head
   eq_refl eq_refl eq_refl eq_refl eq_refl).
Qed.
