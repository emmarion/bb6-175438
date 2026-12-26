From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_link lin3e41_tow lin3e42_fast lin3e34_tr lin3e227_room lin3e288_reserve lin3e288_class lin3e549_field lin3e549_fee lin3e558_quiet lin3e566_stream lin3e570_chain lin3e570_row lin3e570_ready lin3e573_order lin3e583_block.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma identify_input d r e s :
 (0<capital e s)%Z -> rowIn d r=rowIn e s ->
 r=s /\ dlam d=dlam e /\ dkap d=dkap e.
Proof.
 intros H E. pose proof (f_equal (fun f=>f 0) E) as B.
 change (r=s) in B. subst r. split;[reflexivity|].
 pose proof (f_equal (fun f=>f 1) E) as U.
 pose proof (f_equal (fun f=>f 2) E) as V.
 change (scG (dlam d) (dkap d) s=scG (dlam e) (dkap e) s) in U.
 change (scG (dlam d) (dkap d) (scG (dlam d) (dkap d) s)=
         scG (dlam e) (dkap e) (scG (dlam e) (dkap e) s)) in V.
 rewrite U in V. unfold scG in U,V. unfold capital,vL in H.
 assert (L:dlam d=dlam e).
 { apply (Z.mul_reg_r _ _ _ (not_eq_sym (Z.lt_neq _ _ H))). nia. }
 rewrite L in U. split;[exact L|lia].
Qed.
Lemma same_gap d e r j :
 dP d=dP e -> dlam d=dlam e -> dkap d=dkap e ->
 rowGap d r j=rowGap e r j /\ childClock d r=childClock e r.
Proof.
 intros P L C. unfold rowGap,paidGap,fromRow,trainAt,rowCore,cycleCore,childClock.
 rewrite P,L,C. split;reflexivity.
Qed.
Lemma replace_caller d r e s j z w :
 dP d=dP e -> rowIn d r=rowIn e s -> (0<capital e s)%Z ->
 RegA (dP d) -> routePaid e s j -> overRow d r j z w ->
 overRow e s j z w /\ childClock d r=childClock e s.
Proof.
 intros P F B R H [[A _] [V T]].
 destruct (identify_input d r e s B F) as (-> & L & C).
 destruct (same_gap d e s j P L C) as [G Y].
 rewrite P,L,C in A. rewrite G in V. rewrite P in R.
 split;[|exact Y]. split;[split;[exact A|]|exact (conj V T)].
 unfold stocked. rewrite V. change (B0of (dP e) (dM e)<=Z.of_N (rowGap e s j))%Z.
 apply large_B0;[exact R|exact (max_width e (route_lv _ _ _ H))|].
 pose proof (route_rich e s j R H) as Q. unfold rich in Q. lia.
Qed.
