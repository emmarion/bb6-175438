(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e137_to_e293_walk e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up e37_to_e127_toti e38_to_e239_charge
 e39_to_e311_floor e39_to_w48_pow e494_to_h10_route e508_to_e510_size e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
From L3 Require lin3e476_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e514_deficit.
Import lin3e20_zone lin3e223_place lin3e366_join lin3e371_drain lin3e476_step lin3e230_fire lin3e371_end lin3e224_cross lin3e233_train lin3e366_train
 lin3e209_supply lin3e373_return lin3e359_end lin3e35_kap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upstairs ka := Pnx (upperP ka).
Definition extent ka := (2*S (upstairs ka)+2)%nat.
Definition size4 ka := (2*S (Pnx (upstairs ka))+2)%nat.
Lemma exponent_distance ka :
 PEof (upstairs ka)=(jump_at ka+(3*P0K ka+5))%nat.
Proof.
 unfold upstairs,jump_at,jumpSize,throughD,endHeight,depthD,sizeD,z3.
 rewrite upperSize. unfold spanD,next_size,end_size,tsize,qHigh,third,PEof,upperP,Pnx,PK. lia.
Qed.
End lin3e514_deficit.

Module lin3e518_cost.
Import lin3e20_zone lin3e223_place lin3e366_join lin3e371_drain lin3e476_step lin3e230_fire lin3e371_end lin3e224_cross lin3e233_train lin3e366_train
 lin3e209_supply lin3e373_return lin3e359_end lin3e35_kap lin3e514_deficit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma contact_sizes ka :
 let p:=jump_at ka in let q:=PEof (upstairs ka) in
 10<=p /\ p+3<=q<=2*p /\
 next_size (P0K ka)<=depthD ka /\ depthD ka<=throughD ka (depthD ka) /\
 throughD ka (depthD ka)+3<=p.
Proof.
 pose proof (exponent_distance ka).
 unfold jump_at,jumpSize,throughD,endHeight,depthD,sizeD,z3 in *.
 rewrite upperSize in *. unfold upstairs,spanD,next_size,end_size,tsize,qHigh,third,PEof,upperP,Pnx,PK in *.
 lia.
Qed.
End lin3e518_cost.

Module lin3e521_scale.
Import lin3e20_zone lin3e476_step lin3e371_end lin3e233_train lin3e366_train lin3e514_deficit lin3e518_cost.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition dbHeight P p := endHeight (PEof P) p.
Definition dvHeight P p := sizeD (S (Pnx P)) (dbHeight P p-2).
Definition spacing P p := 10<=p /\ p+5<=PEof P<=2*p.
Lemma db_scale P p : spacing P p ->
 (2*P+7<=dbHeight P p /\ dbHeight P p+3<=Pnx P) /\
 dbHeight P p + PEof P = Pnx P + p + 1.
Proof. unfold spacing,dbHeight,endHeight,PEof,Pnx. lia. Qed.
Theorem spacing_step P p : spacing P p ->
 let X:=Pnx P in let t:=dvHeight P p in
 t= dbHeight P p+X+4 /\ PEof X+p+1=t+PEof P /\
 (p+6<=PEof P -> spacing X t).
Proof.
 unfold spacing,dvHeight,dbHeight,endHeight,PEof,Pnx,sizeD,z3. lia.
Qed.
Lemma start_spacing ka : spacing (upstairs ka) (jump_at ka).
Proof.
 destruct (contact_sizes ka) as (H & U & _).
 pose proof (exponent_distance ka). unfold spacing. lia.
Qed.
End lin3e521_scale.

Module lin3e306_descend.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e20_zone lin3e227_upper.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition loose_down P l rho m h Rt :=
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (PEof P) tE) rho)))
   (tc tE *> [S0]^^(h-4) *> den Rt 0inf).
Definition left_gap P u := Z.to_nat (u-tollL P).
End lin3e306_descend.

Module lin3e306_gap.
Import lin3e212_merge lin3e20_zone lin3e227_upper lin3e306_descend lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition short_gap P u :=
 4100<=u-tollL P /\ 2*(u-tollL P)<=p4 (PEof P).
Lemma exact_gap P u : short_gap P u ->
 (4100<=left_gap P u)%nat /\ 2*Z.of_nat (left_gap P u)<=p4 (PEof P).
Proof. unfold short_gap,left_gap;lia. Qed.
Local Opaque tollL.
Definition deficit P r h := lin3e212_merge.debit P r-Z.of_nat (h-4).
End lin3e306_gap.

Module lin3e306_contact.
Import lin3r_rules lin3b1_jump lin3r13_psi lin3r19_jump lin3e9_unit lin3e27_merge lin3e190_merge lin3e212_merge lin3e213_contact
 lin3e20_zone lin3e306_cross lin3e306_descend lin3e42_fast lin3e306_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition contact_mass := lin3e220_merge.mergedMass.
Definition contact_at P r u l R dst :=
 let h:=left_gap P u in let q:=PEof P in let D:=deficit P r h in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 holding (KE,[],q,value q D) (contact_mass P r h) l R dst.
End lin3e306_contact.

Module lin3e537_contact.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb lin3e223_place lin3e41_tow lin3e213_train lin3e230_enter
 lin3e212_merge lin3e213_contact lin3e212_cost lin3e214_ceiling lin3e20_zone lin3e306_cross lin3e227_upper lin3e299_loose lin3e306_descend
 lin3e42_fast lin3e306_gap lin3e306_contact lin3e537_cross lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem lone_descend d r s n G u Rt l :
 let P:=dP d in let h:=left_gap P u in
 (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 loneAdmission d r -> 4100<=h ->
 exists rho m,
 (rho<LpN (PEof P))%N /\ merge_values P r rho m /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 loose_down P (ls l (btoks [bigToken s n])) rho m h Rt.
Proof.
 intros P h T E ((K & P4 & F) & W) H.
 destruct (lin3e224_cross.single r s n G K P4 F W T E) as (a & b & rho & m & (_ & _ & Walk0) & M & A).
 fold P in M,A. replace (2*S P+2) with (PEof P) in M,A by (unfold PEof;lia).
 destruct (mergeB_ok _ _ _ _ _ _ _ _ (Z.to_N (u-tollL P)) (ls l (btoks [bigToken s n]))
   (den Rt 0inf) M ltac:(unfold h,left_gap in H;lia)) as (_ & R & Run).
 exists rho,m. split;[exact R|]. split;[exact A|].
 assert (P1:1<=P) by (unfold P;lia).
 unfold upAt,loose,loose_down. cbn [runsZ].
 rewrite trailRuns_den,denA_some by exact P1. cbn [runsB].
 replace (N.to_nat (Z.to_N (u-tollL P)-4)) with (h-4) in Run by (unfold h,left_gap;lia).
 replace (N.to_nat (Z.to_N (u-tollL P))) with h in Run |- * by (unfold h,left_gap;lia).
 eapply evstep_progress_trans;[apply Walk0|exact Run].
Qed.
Local Open Scope Z_scope.
Lemma lone_band d r h : RegA (dP d) -> loneAdmission d r ->
 2*Z.of_nat h<=p4 (PEof (dP d)) ->
 let P:=dP d in let q:=PEof P in
 p4 q<=2*deficit P r h /\ 2*deficit P r h<3*p4 q.
Proof.
 intros S0 R W P q. destruct (proj2 (lone_range _ _ R)) as [A B].
 pose proof (lin3e212_cost.merge_floor P S0 r A).
 pose proof (lin3e214_ceiling.ceiling P S0 r ltac:(pose proof (proj1 (proj1 S0));unfold P;lia) B).
 unfold deficit,lin3e212_merge.debit,q,P in *. rewrite p4_eq in W |- *. lia.
Qed.
Local Open Scope nat_scope.
Theorem lone_contact d r s n G u Rt l :
 let P:=dP d in
 RegA P -> loneAdmission d r -> short_gap P u ->
 (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 exists dst, upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+ dst /\
 contact_at P r u (ls l (btoks [bigToken s n])) (den Rt 0inf) dst.
Proof.
 intros P R F B L E. destruct (exact_gap P u B) as [A W].
 destruct (lone_descend d r s n G u Rt l L E F A) as (rho & m & X & M & Path).
 set (h:=left_gap P u) in *.
 pose proof (lone_band d r h R F W) as T.
 pose proof (lin3e220_merge.paid_register P r rho m h (ls l (btoks [bigToken s n])) (den Rt 0inf)
    ltac:(lia) X (lin3e220_merge.demand_exact _ _ _ X (proj2 M)) (proj1 M)) as Held.
 cbv zeta in Held.
 replace (lin3e212_merge.debit P r+4-Z.of_nat h)%Z with (deficit P r h) in Held by (unfold deficit;lia).
 eexists. exact (conj Path (conj T Held)).
Qed.
End lin3e537_contact.

Module lin3e537_drive.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e34_tr lin3e223_place lin3e41_tow lin3e230_enter
 lin3e20_zone lin3e299_loose lin3e42_fast lin3e306_gap lin3e306_contact lin3e537_cross lin3e537_contact lin3e526_child lin3e277_balance lin3e276_trail
 lin3e258_forecast lin3e257_budget lin3e257_gate lin3e276_enter.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint pending ds ss r s n l Rt dst C x v {struct ds} : Prop :=
 match ds,ss with
 | [],[]=>r=x /\ contact_at C x v (ls l (btoks [bigToken s n])) (den Rt 0inf) dst
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let a:=outR d r (length rs) in
    let w:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P a g u m /\
    pending tail t (forecast d r w) u m (ls l (btoks Bs)) Rt dst C x v
 | _,_=>False
 end.
Definition drives P ds ss r C x v :=
 forall s n Y, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z ->
 forall l Rt, exists dst,
 upAt P l s n Y (denZ P (zoneT ds ss [loose C v]) Rt) -[tm]->+ dst /\
 pending ds ss r s n l Rt dst C x v.
Lemma final_drive d x v :
 let C:=dP d in
 RegA C -> loneAdmission d x -> short_gap C v ->
 drives C [] [] x C x v.
Proof.
 intros C R F H s n Y L E l Rt.
 destruct (lone_contact d x s n Y v Rt l R F H L E) as (dst & A & I).
 exists dst. exact (conj A (conj eq_refl I)).
Qed.
Theorem route_drive d ds ss r rs G g gf C x v :
 let P:=dP d in let row:lst:=(rs,G,Some g,Some gf) in
 readyRow d r rs G g gf ->
 drives (Pnx P) ds ss (forecast d r (brief row)) C x v ->
 drives P (d::ds) (row::ss) r C x v.
Proof.
 intros P row B N s n Y S0 R l Rt.
 destruct (route_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) M)
   as [A J].
 specialize (Run l (runsZ (Pnx P) (zoneT ds ss [loose C v]) Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
End lin3e537_drive.

Module lin3e539_limit.
Import lin3e20_zone lin3e38_sz lin3e39_sz lin3e42_fast lin3e306_gap lin3e306_contact lin3e371_end lin3e214_ceiling lin3e212_merge lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
 pose proof (lin3e213_train.four_pos q). lia.
Qed.
Definition reward C p x v :=
 let q:=PEof C in let h:=lin3e306_descend.left_gap C v in
 endToken q p (deficit C x h) (contact_mass C x h).
End lin3e539_limit.

Module lin3e560_reward.
Import lin3e41_tow lin3e42_fast lin3e521_scale lin3e539_limit lin3e306_gap lin3e214_end lin3e537_cross lin3e371_end lin3e537_contact lin3e213_contact
 lin3e38_lvk lin3e372_price lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma contact_floor q p D B :
 (10<=p)%nat -> (p+5<=q<=2*p)%nat -> ( 2*D<3*p4 q ->
 p4 (S (endHeight q p))<=endToken q p D B)%Z.
Proof.
 intros L H U.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q p D ltac:(lia) ltac:(pose proof (lin3e213_train.four_pos q);unfold value;lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold endToken,endValue,dvValue,endHeight. lia.
Qed.
Theorem contact_price f p x v :
 let C:=dP f in let e:=dbHeight C p in
 RegA C -> spacing C p -> loneAdmission f x -> short_gap C v ->
 p4 (S e)<=reward C p x v<=16*p4 e.
Proof.
 intros C e R W A H.
 destruct (exact_gap _ _ H) as [J T].
 destruct (lone_band _ _ _ R A T) as [D U].
 destruct (proj2 (lone_range f x A)) as [B M].
 unfold e,dbHeight,reward. destruct W as [L E].
 split.
 - exact (contact_floor _ _ _ _ L E U).
 - apply end_limit;[exact L|exact E|exact D|].
   exact (point_bound C x _ R B M D).
Qed.
End lin3e560_reward.
