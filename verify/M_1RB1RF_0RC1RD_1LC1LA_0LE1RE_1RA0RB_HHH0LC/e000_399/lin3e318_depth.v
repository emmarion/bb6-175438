From L3 Require lin3e137_cnt lin3e221_loop lin3e255_depth lin3e257_measured lin3e259_block lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e284_period lin3e284_shelf lin3e287_level lin3e287_test lin3e288_table lin3e289_level lin3e307_dates lin3e312_block lin3e312_dates lin3e312_root lin3e313_travel lin3e314_clock lin3e315_depth lin3e317_depth lin3e317_miss lin3e318_result lin3e41_fin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e314_clock lin3e287_test lin3e288_table lin3e283_request lin3e137_cnt lin3e312_block lin3e312_dates lin3e312_root lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level lin3e313_travel lin3e317_miss lin3e284_period lin3e255_depth lin3e315_depth lin3e317_depth lin3e318_result.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ChoiceBlock depth :=
 forall n irr l Rt v x u y a j w A b m k top c t,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 let P:=block_prices ka A b m Q in
 5<=ka -> 2<=A -> t<=turns depth -> t<cycle_length m -> uniform (S m) D ->
 DatedInv n N l Rt ds A z Q top c ->
 ((forall i,i<=t -> P i) /\ 2*pairsAt A (Q+t)=2*pairsAt A Q+8*t /\
  exists dst, trip t c dst /\
    DatedInv n N l Rt ds A z (Q+t) (output ka v x u y a j w A b m (S k) Q top t) dst)
 \/
 exists q,q<t /\ (forall i,i<=q -> P i) /\ ~P (S q) /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 resolution n N l Rt (S m) D A z (Q+q) out mid h.
Local Opaque resolution currentR DatedInv output reject_height lin3e314_here.located.
Theorem choice_block depth : LimitBlock depth -> ChoiceBlock depth.
Proof.
 intros Law n irr l Rt v x u y a j w A b m k top c t ka N d f p ds z Q D P K B L W G T.
 destruct (Law n irr l Rt v x u y a j w A b m k top c t K B L W G T)
   as [Full|[q [Bound [Early [Fail [Count [H [mid [Path [End Z0]]]]]]]]]].
 - left. exact Full.
 - right. exists q. refine (conj Bound (conj Early (conj Fail (conj Count _)))).
   intros out r ss h. split;[exact H|]. exists mid.
   refine (conj Path (conj End _)).
   pose proof (shelf_ok n irr Q A b a j w v x u y m (entry_count b m k)
     (dated_budget _ _ _ _ _ _ _ _ _ _ T)) as Ok.
   assert (S0:D 0::row_tail (S m) D=ds).
   { unfold D,table_at. rewrite profile_tail. reflexivity. }
   pose proof (resolve n N l Rt (S m) D v A z (Q+q) out mid h) as R.
   cbv zeta in R. rewrite S0 in R.
   refine (R eq_refl Ok End H (proj1 Z0) _).
   intros g cut Eq Guard. change (h<=S m) in H. rewrite Eq in Guard,H.
   exact (return_at_miss n irr l Rt v x u y a j w A b m k top c q mid g cut
      K B ltac:(clear -W Bound;lia) G (Early q (le_n _)) Fail T End Eq H Guard).
Qed.
Definition DepthInv d := lin3e317_depth.DepthInv d /\ ChoiceBlock d.
Theorem depth_successor d : 3<=d -> DepthInv d -> DepthInv (S d).
Proof.
 intros K [H _]. pose proof (lin3e317_depth.depth_successor d K H) as Next.
 exact (conj Next (choice_block _ (proj2 (proj1 Next)))).
Qed.
Theorem all_depths d : 3<=d -> DepthInv d.
Proof.
 intro K. induction K.
 - pose proof (lin3e317_depth.all_depths 3 (le_n 3)) as H.
   exact (conj H (choice_block _ (proj2 (proj1 H)))).
 - exact (depth_successor _ K IHK).
Qed.
