(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e53_to_e231_rear b2_to_s3_walk d0_to_e18_cycle e137_to_e293_walk e197_to_e356_size e206_to_e618_low e210_to_e690_price
 e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e38_to_e239_charge e39_to_w48_pow e9_to_e16_pi r_to_t_count.
From L3 Require lin3e476_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e514_deficit.
Import lin3e20_zone lin3e223_place lin3e366_join lin3e371_drain lin3e476_step lin3e230_fire lin3e371_end lin3e224_cross lin3e233_train lin3e366_train
 lin3e209_supply lin3e373_return lin3e359_end lin3e35_kap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upstairs ka := Pnx (upperP ka).
Lemma exponent_distance ka :
 PEof (upstairs ka)=(jump_at ka+(3*P0K ka+5))%nat.
Proof.
 unfold upstairs,jump_at,jumpSize,throughD,endHeight,depthD,sizeD,z3.
 rewrite upperSize. unfold spanD,next_size,end_size,tsize,qHigh,third,PEof,upperP,Pnx,PK. lia.
Qed.
End lin3e514_deficit.

Module lin3e521_scale.
Import lin3e20_zone lin3e371_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition dbHeight P p := endHeight (PEof P) p.
Definition spacing P p := 11<=p /\ p+5<=PEof P<=2*p.
End lin3e521_scale.

Module lin3e306_descend.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e20_zone lin3e227_upper.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition loose_down P l rho m g Rt :=
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (PEof P) tE) rho)))
   (tc tE *> [S0]^^g *> den Rt 0inf).
Definition left_gap P u := Z.to_nat (u-tollL P).
End lin3e306_descend.

Module lin3e306_gap.
Import lin3e20_zone lin3e227_upper lin3e306_descend lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition short_gap P u :=
 p4 P<=u-tollL P /\ 2*(u-tollL P)<=p4 (PEof P).
Lemma exact_gap P u : short_gap P u ->
 p4 P<=Z.of_nat (left_gap P u) /\ 2*Z.of_nat (left_gap P u)<=p4 (PEof P).
Proof. unfold short_gap,left_gap. pose proof (four_pos P). lia. Qed.
Local Opaque tollL.
Definition deficit P r h := lin3e212_merge.debit P r+4-Z.of_nat h.
End lin3e306_gap.

Module lin3e306_contact.
Import lin3e213_contact lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition contact_mass := lin3e220_merge.mergedMass.
(* A register that has read a loose row stops with its debit D, whatever the row was. *)
Definition looseStop q (l r:side) c := exists D B,
 (p4 q<=2*D<3*p4 q /\ Z.of_nat B<=256*p4 q)%Z /\ holding (KE,[],q,value q D) B l r c.
End lin3e306_contact.

Module lin3e537_contact.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e27_merge lin3e9_unit lin3e9_inv lin3e223_place lin3e41_tow lin3e230_enter lin3e20_zone
 lin3e227_upper lin3e299_loose lin3e306_descend lin3e42_fast lin3e306_gap lin3e306_contact lin3e525_tick lin3e537_cross lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem lone_descend d r s n G u Rt l :
 let P:=dP d in let h:=left_gap P u in
 (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 budgeted d r [] -> (p4 P<=Z.of_nat h)%Z ->
 exists rho m c,
 (rho<LpN (PEof P))%N /\ (Z.of_N c<=p4 P)%Z /\ costData P r rho m c /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->*
 loose_down P (ls l (btoks [bigToken s n])) rho m (h-N.to_nat c) Rt.
Proof.
 intros P h T E (K & F) H.
 destruct (lin3e224_cross.single r s n G K F T E) as (a & b & h0 & rho & m & c & (_ & _ & Walk0) & (I & Cb & Walk) & A). fold P in I,Cb,Walk,A. rewrite <-p4_eq in Cb.
 assert (Hu:Z.of_nat h=(u-tollL P)%Z) by (pose proof (four_pos P);unfold h,left_gap in *;lia).
 pose proof (Walk (Z.to_N (u-tollL P)) (ls l (btoks [bigToken s n]))
   (den Rt 0inf) ltac:(lia)) as Run.
 exists rho,m,c. split;[exact I|]. split;[exact Cb|]. split;[exact A|].
 assert (P1:1<=P) by (pose proof (proj1 (proj1 (proj1 K)));unfold P;lia).
 unfold upAt,loose,loose_down. cbn [runsZ].
 rewrite trailRuns_den,denA_some. cbn [runsB].
 replace (N.to_nat (Z.to_N (u-tollL P)-c)) with (h-N.to_nat c) in Run by (unfold h,left_gap;lia).
 eapply evstep_trans;[apply Walk0|exact Run].
Qed.
Local Open Scope Z_scope.
Lemma point_bound P v h :
 let q:=PEof P in
 RegA P -> 0<=v -> 4*v<=4^Z.of_nat P ->
 p4 q<=2*deficit P v h -> Z.of_nat (contact_mass P v h)<=256*p4 q.
Proof.
 intros q A R U Low.
 pose proof (proj1 A) as H.
 pose proof (lin3e214_ceiling.ceiling P A v ltac:(pose proof (proj1 H);lia) U) as D.
 change (2*lin3e212_merge.debit P v<3*4^Z.of_nat q) in D.
 rewrite <-p4_eq in D. unfold deficit in Low.
 apply (lin3e220_merge.merged_bound P v h H R U). fold q.
 pose proof (lin3e93_sweep.four_pos q). lia.
Qed.
Local Open Scope nat_scope.
Theorem lone_contact d r s n G u Rt l :
 let P:=dP d in
 RegA P -> budgeted d r [] -> short_gap P u ->
 (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 exists dst, upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->* dst /\
 looseStop (PEof P) (ls l (btoks [bigToken s n])) (den Rt 0inf) dst.
Proof.
 intros P R F B L E. destruct (exact_gap P u B) as [A W].
 destruct (lone_descend d r s n G u Rt l L E F A) as (rho & m & c & X & Fit & M & Path).
 fold P in Fit,X,M. set (h:=left_gap P u) in *. assert (Fc:(N.to_nat c<=h)%nat) by (clear -Fit A;lia).
 pose proof (lin3e220_merge.paid_register P r rho m c h (ls l (btoks [bigToken s n])) (den Rt 0inf)
    Fc X (lin3e220_merge.demand_exact _ _ _ _ X (proj2 M)) (proj1 M)) as Held.
 destruct (lone_range d r F) as [R0 R1].
 pose proof (lin3e220_merge.contact_range P r h R R0 R1 ltac:(pose proof (lin3e137_cnt.pow4_lin P);pose proof (proj1 (proj1 R));rewrite p4_eq in A;lia) W) as T.
 eexists. split;[exact Path|]. do 2 eexists. split;[|exact Held].
 exact (conj T (point_bound P r h R R0 R1 (proj1 T))).
Qed.
End lin3e537_contact.

Module lin3e520_gaps.
Import lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fresh y : list lev := [([N.of_nat (y-2)],None,None)].
End lin3e520_gaps.

Module lin3e537_drive.
Import lin3e223_place lin3e41_tow lin3e20_zone lin3e299_loose lin3e42_fast lin3e306_gap lin3e306_contact lin3e525_tick lin3e537_contact lin3e280_gap
 lin3e529_install lin3e520_gaps.
Local Open Scope nat_scope.
(* The first contact of a row: it reads the loose row that its parent has sent. *)
Theorem loose_exit d x v : let C:=dP d in
 RegA C -> budgeted d x [] -> short_gap C v -> exits C x [loose C v] (looseStop (PEof C)) (fun y=>fresh (y+2)).
Proof.
 intros C R F H Rt s n Y l L E.
 destruct (lone_contact d x s n Y v Rt l R F H L E) as (dst & A & I).
 exists dst,[bigToken s n]. split;[exact A|]. split;[constructor;[unfold bigToken;lia|constructor]|].
 split;[exact I|]. intros y W.
 pose proof (restore_row C x [] s n [bigToken s n] (N.of_nat (y+2)) W eq_refl) as B.
 replace (N.to_nat (N.of_nat (y+2)-2)) with y in B by lia.
 unfold restored in B. replace (N.of_nat (y+2)-2)%N with (N.of_nat (y+2-2)) in B by lia. exact B.
Qed.
End lin3e537_drive.
