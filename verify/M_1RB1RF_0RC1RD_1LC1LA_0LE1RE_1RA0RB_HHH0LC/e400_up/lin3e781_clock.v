From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_core lin3e570_block lin3e570_ready lin3e570_row lin3e584_plan lin3e584_row lin3e617_path lin3e634_seed lin3e635_stream lin3e636_base lin3e636_ports lin3e642_pay lin3e688_leaf lin3e689_next lin3e763_chain lin3e779_clock lin3e780_size lin3e781_input lin3e781_shift.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e221_loop lin3e565_seed lin3e566_core lin3e570_row lin3e570_ready lin3e570_block lin3e584_plan lin3e584_row lin3e617_path lin3e635_stream lin3e636_ports lin3e636_base lin3e688_leaf lin3e689_next lin3e634_seed lin3e642_pay lin3e763_chain lin3e779_clock lin3e780_size lin3e781_input lin3e781_shift.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque amount profile dP clockAt lin3e570_slots.keptAt.
Lemma append_call ds P g u C f i z d r j w :
 callers ds P g u C f i z -> i=thirdDate j ->
 callers [(d,r)] C f z (Pnx (dP d)) (childClock d r) j w ->
 callers (ds++[(d,r)]) P g u (Pnx (dP d)) (childClock d r) j w.
Proof.
 intro T. induction T as [|a b xs s t M h i z Reg Over L IH];intros E End.
 - exact End.
 - apply (oneCaller a b _ s t _ _ _ _ Reg).
   + rewrite time_tail,<-E. exact Over.
   + exact (IH E End).
Qed.
Lemma append_shift n D d r R j w c :
 RegA (dP d) -> (2<=dlam d)%Z ->
 shifted (clockState n D (dP d) (rowIn d r)) d r 1 R (S j) w c ->
 clockState n (D++[(d,r)]) (Pnx (dP d)) (childClock d r) R j w c.
Proof.
 intros Reg L (z & B & s & Root & Calls & End).
 unfold beside,parent_age in B. unfold parent_age in Root,Calls,End.
 replace (1+4*S j+4) with (thirdDate j) in * by (unfold thirdDate;lia).
 replace (1+4*S j) with (localDate j) in B by (unfold localDate;lia).
 rewrite kept_gap in B by exact L.
 exists s. rewrite time_tail. split;[exact Root|]. split;[|exact End].
 eapply (append_call _ _ _ _ _ _ _ _ d r j w Calls eq_refl).
 exact (oneCaller d r [] z w _ _ j w Reg B (noCaller _ _ j w)).
Qed.
Definition earlyClock n z :=
 let k:=level n in let d:=profile k (S z) in
 prepaid (clockState n (leaders k (S z)) (dP d) (rowIn d (amount k (S z)))).
Theorem early_alignment n z R j w c :
 let k:=level n in let d:=profile k z in let r:=amount k z in
 7<=k -> z+6<=k ->
 shifted (clockState n (leaders k z) (dP d) (rowIn d r)) d r 1 R (S j) w c ->
 earlyClock n z R (S j) w c.
Proof.
 intros k d r K L A.
 pose proof (proj1 (first_blocks k z K L)) as [F _].
 pose proof (proj1 (proj2 (proj1 (proj1 (F 1 ltac:(lia)))))) as M.
 pose proof (append_shift n _ d r _ j _ _
   (regA_PL k (S (S (rowIndex z))) ltac:(lia)) M A) as H.
 change (clockState n (leaders k (S z)) (Pnx (dP (profile k z))) (rowClock k z) R j w c) in H.
 rewrite <-(proj1 (profile_next k z)),clock_child in H. exact H.
Qed.
Theorem early_clock_visits n z :
 let k:=level n in let D:=leaders k (S z) in let f:=profile k (S z) in
 let X:=next_input (profile k z) (amount k z) 1 in
 7<=k -> z+7<=k ->
 visits n (S (length D)) (fun j=>visitDate D (j-1)) (dP f)
   (rowIn f X) (S (visits_left (k-7-z))) (earlyClock n z).
Proof.
 intros k D f X K L.
 replace (k-7-z) with (k-6-S z) by lia.
 exact (prepaid_visits _ _ _ _ _ _ _ _ (proj2 (predecessor k z K ltac:(lia)))
   (early_visits n (S z) K ltac:(fold k;lia))).
Qed.
