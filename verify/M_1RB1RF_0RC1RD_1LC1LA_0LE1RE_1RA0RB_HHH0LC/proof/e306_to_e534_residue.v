(* 22 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e137_to_e293_walk e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up e37_to_e127_toti e38_to_e239_charge
 e39_to_e311_floor e39_to_w48_pow e481_to_e597_fixed e494_to_h10_route e508_to_e510_size e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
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
Import lin3r_rules lin3b1_jump lin3r13_psi lin3r19_jump lin3e9_unit lin3e27_merge lin3e190_merge lin3e212_merge lin3e213_contact lin3e220_boundary
 lin3e20_zone lin3e306_cross lin3e306_descend lin3e42_fast lin3e306_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition contact_mass P r h :=
 Z.to_nat (r+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat h).
Lemma merged_data P r rho m h :
 (rho<LpN (PEof P))%N -> merge_values P r rho m -> 4<=h ->
 let q:=PEof P in let F:=evenF q in
 (rho<=maxSN F)%N /\ debt q rho (h-4)=deficit P r h /\
 mass F rho (N.to_nat m) (h-4)=contact_mass P r h.
Proof.
 intros J [O D] H q F.
 assert (A:(rho<=maxSN F)%N) by (change (rho<=LpN (PEof P)-1)%N;lia).
 pose proof (used_psi F rho rho (or_introl eq_refl) A (N.le_refl _)) as E.
 rewrite N.sub_diag in E.
 change (psi F rho=(128*4^Z.of_nat P*r+PEc (S P) (KR P) true)%Z) in D.
 split;[exact A|]. split.
 - unfold debt,deficit,lin3e212_merge.debit. unfold F,evenF in E,D. unfold evenF,q in *. lia.
 - replace ((128*4^Z.of_nat P+1)*r)%Z with (128*4^Z.of_nat P*r+r)%Z in O by ring.
   unfold mass,contact_mass. unfold psi in D. lia.
Qed.
Definition contact_at P r u l R :=
 let h:=left_gap P u in
 point (PEof P) (deficit P r h) (contact_mass P r h) l R.
Definition contact_info P r u :=
 let h:=left_gap P u in let q:=PEof P in let D:=deficit P r h in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\ ready q D (contact_mass P r h).
End lin3e306_contact.

Module lin3e537_contact.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb lin3e223_place lin3e41_tow lin3e213_train lin3e230_enter
 lin3e212_merge lin3e220_boundary lin3e212_cost lin3e214_ceiling lin3e20_zone lin3e306_cross lin3e227_upper lin3e299_loose lin3e306_descend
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
 intros P h T E F H. pose proof (proj1 (proj1 F)) as K.
 destruct (lone_cross d r s n G T E F) as (a & b & rho & m & (_ & _ & Walk0) & M & A).
 destruct (mergeB_ok _ _ _ _ _ _ _ _ (Z.to_N (u-tollL P)) (ls l (btoks [bigToken s n]))
   (den Rt 0inf) M ltac:(unfold h,left_gap in H;lia)) as (_ & R & Run).
 exists rho,m. split;[exact R|]. split;[exact A|].
 assert (P1:1<=P) by (unfold P;pose proof (proj1 K);lia).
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
 contact_info P r u /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 contact_at P r u (ls l (btoks [bigToken s n])) (den Rt 0inf).
Proof.
 intros P R F B L E. destruct (exact_gap P u B) as [A W].
 destruct (lone_descend d r s n G u Rt l L E F A) as (rho & m & X & M & Path).
 set (h:=left_gap P u) in *. set (q:=PEof P) in *.
 pose proof (lone_band d r h R F W) as T. cbv zeta in T. fold P q in T.
 destruct (merged_data _ _ _ _ h X M ltac:(lia)) as (C & Y & Z0).
 pose proof (signed_contact q rho (N.to_nat m) (h-4) 0 (ls l (btoks [bigToken s n])) (den Rt 0inf) C) as D.
 cbv zeta in D. fold P q in Y,Z0. rewrite Y,Z0 in D.
 destruct D as [Run Cut].
 destruct (select_contact _ _ _ _ _ _ _ Cut) as (_ & _ & _ & Ready).
 pose proof (four_pos q) as Pos.
 split.
 - split;[exact T|]. apply Ready. cbv zeta in T. clear - T Pos. lia.
 - eapply progress_evstep_trans;[exact Path|exact Run].
Qed.
End lin3e537_contact.

Module lin3e537_drive.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e34_tr lin3e223_place lin3e41_tow lin3e230_enter
 lin3e20_zone lin3e299_loose lin3e42_fast lin3e306_gap lin3e306_contact lin3e537_cross lin3e537_contact lin3e526_child lin3e277_balance lin3e276_trail
 lin3e258_forecast lin3e257_budget lin3e257_gate lin3e276_enter.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint pending ds ss r s n l Rt dst C x v {struct ds} : Prop :=
 match ds,ss with
 | [],[]=>r=x /\ contact_info C x v /\
   dst=contact_at C x v (ls l (btoks [bigToken s n])) (den Rt 0inf)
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
 destruct (lone_contact d x s n Y v Rt l R F H L E) as [I A].
 eexists. exact (conj A (conj eq_refl (conj I eq_refl))).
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
 pose proof (L_A P H). pose proof (n_A P H). pose proof (A_big P H).
 pose proof (OGPE_R P H).
 pose proof (compare_p4 P q ltac:(unfold q,PEof;lia)) as B. rewrite (p4_eq P) in B.
 unfold contact_mass. rewrite Z2Nat.id by lia. lia.
Qed.
Definition reward C p x v :=
 let q:=PEof C in let h:=lin3e306_descend.left_gap C v in
 endToken q p (deficit C x h) (contact_mass C x h).
End lin3e539_limit.

Module lin3e540_cross.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e257_budget lin3e258_forecast lin3e526_child lin3e42_fast lin3e537_cross lin3e537_drive lin3e306_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque forecast.
Inductive descend : nat -> list ldat -> list lst -> Z -> nat -> Z -> Z -> Prop :=
| touch w x v : RegA (dP w) -> loneAdmission w x -> short_gap (dP w) v ->
    descend (dP w) [] [] x (dP w) x v
| through w ds ss r rs G g gf C x v :
   let row:lst:=(rs,G,Some g,Some gf) in
   charged w r rs G g gf ->
   descend (Pnx (dP w)) ds ss (forecast w r (brief row)) C x v ->
   descend (dP w) (w::ds) (row::ss) r C x v.
Lemma descend_sound P ds ss r C x v :
 descend P ds ss r C x v -> drives P ds ss r C x v.
Proof.
 intro D. induction D.
 - exact (final_drive _ _ _ H H0 H1).
 - exact (route_drive _ _ _ _ _ _ _ _ _ _ _ (old_ready _ _ _ _ _ _ H) IHD).
Qed.
End lin3e540_cross.

Module lin3e564_request.
Import lin3e476_step lin3e521_scale lin3e514_deficit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition riseHeight k := dvHeight (upstairs k) (jump_at k).
End lin3e564_request.

Module lin3e516_value.
Import lin3e27_geo lin3e511_scale lin3e238_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition boost := 10+(lam2-1)*lift3 0.
Definition bump d := boost*weight d (d-1).
Definition smallPart d := 6400+87*bump d.
Definition highPart d := 32000+30*bump d.
Lemma lift_zero a : exists b,lift3 a=lift3 0+a*b.
Proof.
 exists ((365464800995110093780927098983457557850227834880000*a^2-
 41793060022660695585263629879170058240*a-9558566851143244999296128)*weight3).
 unfold lift3,slope3. ring.
Qed.
Lemma adjust u k l f p a w M b c :
 15*u= -f-(87+30*a)*w+M*b -> 15*k=(lam2-1)*f+M*c ->
 f=5960*a+115 -> 3*p=184*a-40 ->
 15*(-3*(4*p+8)-9-(18*p+17+10*u+l*vL lam2 k u))=
 6400+87*((10+(lam2-1)*l)*w)+a*(32000+30*((10+(lam2-1)*l)*w))
 -M*(10*b+l*((lam2-1)*b+c)).
Proof.
 intros U K -> P.
 replace (15*(-3*(4*p+8)-9-(18*p+17+10*u+l*vL lam2 k u))) with
   (-150*(3*p)-750-10*(15*u)-l*((lam2-1)*(15*u)+15*k)) by (unfold vL;ring).
 rewrite P,U,K. ring.
Qed.
End lin3e516_value.

Module lin3e536_block.
Import lin3e20_zone lin3e42_fast lin3e297_threshold lin3e227_upper lin3e525_tick lin3e306_gap lin3e306_descend lin3e212_cost lin3e212_merge
 lin3e536_flow lin3e41_tow lin3e34_tr lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4 tollL.
Lemma budget_max d r rs : budgeted d r rs -> 0<=dM d.
Proof.
 intros [(_ & _ & _ & L & _) [_ [A B]]].
 destruct rs as [|x xs].
 - change (newL (dP d) r []) with [r] in B. inversion B as [|? ? [[U V] _] _]. lia.
 - inversion A as [|? ? [U V] _]. lia.
Qed.
Lemma gap_too_small C r M : RegA C -> narrowSeed C r -> 0<=M ->
 Z.of_N (Z.to_N (r-tollL C))<MRof C M+4.
Proof.
 intros R [H U] A. pose proof (lin3e297_threshold.merge_floor C M R A).
 replace (PEof C) with (4+(C+C))%nat in U by (unfold PEof;lia).
 rewrite p4plus in U. change (p4 4) with 256 in U. rewrite Z2N.id by lia. lia.
Qed.
Theorem no_upper_merge C r x z : RegA C -> narrowSeed C r ->
 ~Rise C x [([sixGap C],Some (Z.to_N (r-tollL C)),None)] z.
Proof.
 intros R H T. inversion T;subst.
 match goal with
 | A:budgeted ?d ?v ?rs, B:readyGap ?d _ |- _ =>
   pose proof (gap_too_small _ _ _ R H (budget_max d v rs A)) as L;
   destruct B as [_ [_ V]];exact (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ V L))
 end.
Qed.
Theorem merge_debt C r x : RegA C -> narrowSeed C r -> 0<=x ->
 let h:=left_gap C r in
 short_gap C r /\ 3*p4 (PEof C)<4*lin3e306_gap.deficit C x h.
Proof.
 intros R [H U] X h.
 pose proof (lin3e212_cost.merge_floor C R x X) as F. rewrite <-p4_eq in F.
 change (p4 (PEof C)<debit C x) in F.
 unfold short_gap,lin3e306_gap.deficit,h,left_gap. lia.
Qed.
End lin3e536_block.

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

Module lin3e516_credit.
Import lin3e508_dist lin3e510_size lin3e511_scale lin3e516_value lin3e93_sweep.
Local Open Scope Z_scope.
Definition reach_width d := widthR (spanT (S (S d))).
Lemma bump_bound d :
 1<=bump d /\ 65536*bump d<=p4 (reach_width d).
Proof.
 destruct (weight_bound d (d-1) ltac:(lia)) as [L U].
 assert (B:1<=boost /\ boost<=p4 128).
 { split;apply Z.lt_le_incl;reflexivity. }
 unfold bump. replace (reach_width d) with (128+widthR (spanT d))%nat by
   (unfold reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
 rewrite quad_plus. split;nia.
Qed.
End lin3e516_credit.

Module lin3e522_turn.
Import lin3e27_geo lin3e39_link lin3e39_inst lin3e516_value.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma age_algebra s f a l k x m u v :
 15*(s-x)=f+a+u*m -> 15*vL l k x= -(l-1)*a+v*m ->
 15*(s-reG l k x)=f+muL l*a+(u-4*v)*m /\
 15*vL l k (reG l k x)= -(l-1)*(muL l*a)+muL l*v*m.
Proof.
 intros E V. split.
 - replace (15*(s-reG l k x)) with (15*(s-x)-4*(15*vL l k x)) by
      (unfold reG,vL,muL;ring).
   rewrite E,V. unfold muL. ring.
 - rewrite vL_reG. replace (15*(muL l*vL l k x)) with (muL l*(15*vL l k x)) by ring.
   rewrite V. ring.
Qed.
Definition stretched d j := muL lam3^Z.of_nat j*bump d.
Definition ageSmall d j := 6400+87*stretched d j.
Definition ageHigh d j := 32000+30*stretched d j.
End lin3e522_turn.

Module lin3e522_width.
Import lin3e27_geo lin3e508_dist lin3e511_scale lin3e39_inst lin3e516_value lin3e516_credit lin3e93_sweep lin3e522_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition ageWidth d j := (reach_width d+75*j)%nat.
Definition ageLength ka d j := (ka+ageWidth d j-1)%nat.
Lemma stretched_shape d j : (15|stretched d j) /\ (p4 (spanT d)|stretched d j).
Proof.
 destruct (weight_shape d (d-1)) as [[a E] [b F]].
 unfold stretched,bump. split.
 - exists (muL lam3^Z.of_nat j*boost*a). rewrite E. ring.
 - exists (muL lam3^Z.of_nat j*boost*b). rewrite F. ring.
Qed.
Lemma stretched_bound d j :
 1<=stretched d j /\ 65536*stretched d j<=p4 (ageWidth d j).
Proof.
 assert (L:1<=muL lam3 /\ muL lam3<=p4 75) by (vm_compute;split;discriminate).
 induction j as [|j [B U]].
 - unfold stretched,ageWidth. rewrite Nat.mul_0_r,Nat.add_0_r.
   change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l. apply bump_bound.
 - replace (ageWidth d (S j)) with (75+ageWidth d j)%nat by (unfold ageWidth;lia).
   rewrite quad_plus.
   replace (stretched d (S j)) with (muL lam3*stretched d j)
    by (unfold stretched;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   split;[nia|]. replace (65536*(muL lam3*stretched d j)) with (muL lam3*(65536*stretched d j)) by ring.
   apply Z.mul_le_mono_nonneg;lia.
Qed.
End lin3e522_width.

Module lin3e534_size.
Import lin3e508_dist lin3e510_size lin3e511_scale lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched.
Definition arc d j := ageWidth (d+2) j.
Definition crossAge d j := stretched d j+4*stretched (d+2) j.
Definition baseLo d j := 32285+87*crossAge d j.
Definition baseHi d j := 160000+30*crossAge d j.
Definition extent ka := (2*S (upstairs ka)+2)%nat.
Lemma pair_shape d j : (15|crossAge d j) /\ (p4 (spanT d)|crossAge d j).
Proof.
 destruct (stretched_shape d j) as [[a A] [b B]].
 destruct (stretched_shape (d+2) j) as [[c C] [f F]].
 unfold crossAge. split.
 - exists (a+4*c). rewrite A,C. ring.
 - exists (b+4*f*p4 16). rewrite B,F.
   replace (spanT (d+2)) with (spanT d+16)%nat by (unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
   rewrite quad_plus. ring.
Qed.
Lemma parts d j :
 32285<=baseLo d j /\ 32*baseLo d j<=p4 (arc d j) /\
 160000<=baseHi d j /\ 32*baseHi d j<=p4 (arc d j).
Proof.
 destruct (stretched_bound d j) as [B U].
 destruct (stretched_bound (d+2) j) as [C V].
 assert (T:p4 (ageWidth d j)<=p4 (arc d j))
   by (apply quad_le;unfold arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia).
 assert (G:16777216<=p4 (arc d j)).
 { apply (quad_le 12 (arc d j) ltac:(unfold arc,ageWidth,reach_width,widthR;lia)). }
 fold (arc d j) in V. unfold baseLo,baseHi,crossAge. lia.
Qed.
End lin3e534_size.

Module lin3e555_credit.
Import lin3e511_scale lin3e510_size lin3e516_credit lin3e522_width lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition creditWidth d := (18+8*d)%nat.
Lemma credit_room d j : (2<=d /\ j<=d)%nat ->
 240*Z.of_nat (ageWidth d j)<=p4 (creditWidth d).
Proof.
 intros J. pose proof (room_t (creditWidth d-1) ltac:(unfold creditWidth;lia)) as H.
 replace (creditWidth d) with (S (creditWidth d-1)) by (unfold creditWidth;lia).
 rewrite quad_step. unfold creditWidth,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia.
Qed.
End lin3e555_credit.

Module lin3e563_width.
Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition fitPrice ka t r w :=
 (12<=t<=ka /\ t<=r /\ r<=36*ka)%nat /\
 240*Z.of_nat r<=p4 t /\ (15|w) /\ (p4 t|w) /\
 32285<=32285+87*w /\ 32*(32285+87*w)<=p4 r /\
 160000<=160000+30*w /\ 32*(160000+30*w)<=p4 r.
End lin3e563_width.

Module lin3e563_words.
Import lin3s7_blk lin3e510_spans lin3e563_width lin3e93_sweep.
Local Open Scope Z_scope.
Lemma fitting_words ka t r w y :
 fitPrice ka t r w ->
 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros ((T & J & _) & V & [u Eq] & [q Q] & C & L & _) E h M a U.
 destruct (two_words 9 t ka r 32285 1 4 (32285+87*w) (160000+30*w) y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) J V
   ltac:(exists (87*q);rewrite Q;ring) ltac:(intros [v F];rewrite Eq in F;clear - F;lia) ltac:(lia) ltac:(lia) E U) as (Low & W).
 split;[exact (proj1 (Low 1%nat 1%N ltac:(lia)))|]. split;[exact (proj2 (Low 1%nat 0%N ltac:(lia)))|exact W].
Qed.
End lin3e563_words.

Module lin3e534_residue.
Import lin3e522_turn lin3e534_size.
Local Open Scope Z_scope.
Lemma low_terms d j :
 baseLo d j=285+ageSmall d j+4*ageSmall (d+2) j /\
 baseHi d j=ageHigh d j+4*ageHigh (d+2) j.
Proof. unfold baseLo,baseHi,ageSmall,ageHigh,crossAge. split;ring. Qed.
End lin3e534_residue.
