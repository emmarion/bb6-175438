(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e101_to_i18_meter e121_to_e202_path e137_to_e293_walk e17_to_e54_endl
 e197_to_e356_size e201_to_e203_parent e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e27_to_e38_up e33_to_e509_amount e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
From L3 Require lin3e16_child.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e225_path.
Import lin3e218_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition childP n := S (depth n).
End lin3e225_path.

Module lin3e226_space.
Import lin3e20_zone lin3e213_pair lin3e203_parent lin3e216_five lin3e217_train lin3e218_return lin3e221_loop lin3e223_place lin3e224_cross
 lin3e225_path lin3e226_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition exitSize n := trainExit (qHigh (level n)) (childP n).
Lemma exit_scale n :
 10<=childP n /\ childP n+4<=qHigh (level n)<=2*depth n+4 /\
 depth n<=exitSize n<=3*depth n+7.
Proof.
 destruct (older_sizes n) as (T & _).
 unfold exitSize,trainExit,childP,qHigh,level,upperP,Pnx,depth,height,sizeM,PEof in *.
 unfold sizeV,countT,lin3e209_supply.tsize,lin3e35_kap.PK in *. lia.
Qed.
End lin3e226_space.

Module lin3e227_room.
Import lin3e38_sz lin3e42_fast lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma merge_cap P M : RegA P -> M<=11*4^Z.of_nat P ->
 B0of P M<=2048*(p4 P*p4 P).
Proof.
 intros A B. rewrite p4_eq.
 destruct (lin3e212_cost.bill_form _ A M) as (Big & _ & Q & _ & _ & Eq).
 replace (lin3e20_zone.PEof P) with (2*S P+2)%nat in Eq by (unfold lin3e20_zone.PEof;lia).
 pose proof (proj1 A) as H. pose proof (L_A _ H) as L.
 unfold B0of,MRof. rewrite (KR_R _ H) at 1. rewrite (UK_R _ H),(lin3e39_sz.cOv_R _ H (proj1 (proj2 A))).
 set (a:=4^Z.of_nat P) in *.
 assert (a*M<=11*(a*a)) by (clear - Big B;nia).
 assert (3*(a*Z.of_nat P)<=a*a) by (clear - Big Q;nia).
 assert (1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma large_B0 P M G : RegA P -> 4*M<=4^Z.of_nat P ->
 2048*(p4 P*p4 P)<=Z.of_N G -> B0of P M<=Z.of_N G.
Proof.
 intros R B H. eapply Z.le_trans;[apply merge_cap;[exact R|pose proof (A_big _ (proj1 R));lia]|exact H].
Qed.
End lin3e227_room.

Module lin3e229_hit.
Import lin3e27_merge lin3e9_unit lin3e38_sz lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition hitCost P b c :=
 (128*4^Z.of_nat P+1)*b+OGc (S P) (KR P)-4+4*c-KR P-tollL P.
Definition hitValue P d g :=
 128*4^Z.of_nat P*d+PEc (S P) (KR P)-(g-4)+(4*Z.of_nat (2*S P+2)+8).
Definition hitY P b c d :=
 4^Z.of_nat P*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c.
Lemma hit_closed P b c d : RegSz P ->
 hitValue P d (hitCost P b c)=hitY P b c d.
Proof.
 intro H. unfold hitValue,hitCost,hitY.
 pose proof (EzR _ H). nia.
Qed.
Lemma hit_band P b c d :
 RegSz P -> 0<=b<=d -> 4*c<=4^Z.of_nat P -> 4*d<=4^Z.of_nat P -> 3<=hitY P b c d.
Proof.
 intros R B T D. pose proof (A_big _ R). pose proof (n_A _ R). unfold hitY.
 pose proof (Z.mul_nonneg_nonneg (4^Z.of_nat P) (d-b) ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e229_hit.

Module lin3e230_cost.
Import lin3e16_child lin3e9_unit lin3e27_law lin3e42_fast lin3e34_tr lin3e227_room lin3e227_upper lin3e39_sz lin3e35_hcr lin3e93_sweep lin3e20_zone.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition thirdGap (P:nat) (gf:N) :=
 Z.of_N gf-Z.of_nat (debc (2*P+3))-U16' P.
(* The child settles in at most this many cells of its gap. *)
Definition childRoom P gf := 4*Z.of_nat (S (Pnx P))<=thirdGap P gf.
Definition childGap P gf (e:N) := Z.to_N (thirdGap P gf+4-Z.of_N e).
Lemma cost_child P : RegA P ->
 Z.of_nat (debc (2*P+3))+U16' P<=1024*(p4 P*p4 P).
Proof.
 intros (R & C & _).
 rewrite (ccU_R _ R C), p4_eq.
 pose proof (pow4_L (2*P+3)) as H.
 replace (Z.of_nat (S (2*P+3))) with (Z.of_nat P+Z.of_nat P+4) in H by lia.
 rewrite !Z.pow_add_r in H by lia. change (4^4) with 256 in H. nia.
Qed.
Lemma cost_merge P b : RegA P -> 4*b<=4^Z.of_nat P ->
 KR P + tollL P + 8 + MRof P b<=2048*(p4 P*p4 P).
Proof.
 intros R B. pose proof (merge_cap P b R ltac:(pose proof (lin3e38_sz.A_big _ (proj1 R));lia)) as H.
 unfold B0of in H. fold (tollL P) in H. lia.
Qed.
End lin3e230_cost.

Module lin3e230_enter.
Import lin3m2_ahalf lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3e20_zone lin3e20_asc lin3e9_inv lin3e16_child lin3e27_law
 lin3e230_cost lin3e17_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition upAt P l s n G r :=
 cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> r).
Theorem enter_child P s n G Gs g gf Bs s1 n1 Ge rhoE nE c s2 inc e :
 Crosses P s n G Gs Bs s1 n1 Ge ->
 merges P s1 n1 Ge rhoE nE c -> (c<=g)%N ->
 Child (2*P+3) rhoE (g-c) s2 inc e -> childRoom P gf ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (childGap P gf e) (den Rt 0inf).
Proof.
 intros (_ & _ & R) EM Hg (_ & He & Up & _) Hy l Rt.
 pose proof (proj2 (proj2 EM) g (ls l (btoks Bs)) (WOv (PEof P) *> [S0]^^(N.to_nat gf) *> den Rt 0inf) Hg) as W.
 unfold upAt,denZ. cbn [runsZ]. rewrite trailRuns_den,denA_some.
 unfold runsB. rewrite sRuns_den,lin3d40_bridge.den_cons1.
 eapply evstep_progress_trans;[apply R|]. eapply evstep_progress_trans;[exact W|].
 rewrite lin3d31_orbit.phiO_N.
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia).
 rewrite N2Nat.inj_add.
 replace (S (Pnx P)) with (2*(2*P+3)+3)%nat by (unfold Pnx;lia). apply Up.
 unfold childRoom in Hy. replace (S (Pnx P)) with (2*(2*P+3)+3)%nat in Hy by (unfold Pnx;lia).
 unfold childGap,thirdGap,U16' in *. pose proof (lin3e16_child.U16_nonneg (2*P+3)). lia.
Qed.
End lin3e230_enter.

Module lin3e230_tight.
Import lin3r13_psi lin3e27_merge lin3e9_unit lin3m2_ahalf lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma no_loss z : z<=Z.of_N (Z.to_N z).
Proof. destruct (Z_le_dec 0 z);[rewrite Z2N.id by lia;lia|lia]. Qed.
Local Opaque KR PEc cOv tollL psi.
End lin3e230_tight.

Module lin3e230_fire.
Import lin3e20_zone lin3e223_place.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition third ka := S (Pnx (upperP ka)).
End lin3e230_fire.

Module lin3e232_psi.
Import lin3e20_zone lin3e16_child lin3e27_law lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* The value of a child against the square of the scale of its parent; a : its charge, four blanks a level included. *)
Lemma child_value P a : let q:=(2*S P+2)%nat in
 CD P-30*FF (2*P+3)*a=88*p4 (S (Pnx P))-120*(p4 q*(a+(4*Z.of_nat q+8)))-120*Z.of_nat q-367 /\ p4 (S (Pnx P))=4*(p4 q*p4 q).
Proof.
 intro q. unfold CD,FF. rewrite !p4_eq.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,(Nat2Z.inj_add q q),!Z.pow_succ_r,Z.pow_add_r by lia.
 replace (Z.of_nat (2*P+3)) with (Z.of_nat q-1) by (unfold q;lia). split;ring.
Qed.
Lemma psi_lower P a :
 (3<=P)%nat ->
 2*(a+(4*Z.of_nat (2*S P+2)+8))<=5*p4 (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*(CD P-30*FF (2*P+3)*a).
Proof.
 intros H B. destruct (child_value P a) as (E & F). rewrite E,F.
 pose proof (lin3e38_lvk.p4_lin (2*S P+2) ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (2*S P+2)) ltac:(lia) B). nia.
Qed.
End lin3e232_psi.

Module lin3e232_high.
Import lin3e20_zone lin3e16_child lin3e27_law lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_region P a :
 (5<=P)%nat ->
 4*(a+(4*Z.of_nat (2*S P+2)+8))<=p4 (2*S P+2) ->
 15*5*p4 (S (Pnx P))<=CD P-30*FF (2*P+3)*a.
Proof.
 intros H B. destruct (lin3e232_psi.child_value P a) as (E & F). rewrite E,F.
 pose proof (lin3e38_lvk.p4_lin (2*S P+2) ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (2*S P+2)) ltac:(lia) B). nia.
Qed.
End lin3e232_high.

Module lin3e233_middle.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone lin3e16_child lin3e27_law lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_ceiling P a :
 0<=a+(4*Z.of_nat (2*S P+2)+8) ->
 CD P-30*FF (2*P+3)*a<=88*p4 (S (Pnx P)).
Proof.
 intro B. destruct (lin3e232_psi.child_value P a) as (E & _). rewrite E. pose proof (Z.mul_nonneg_nonneg (p4 (2*S P+2)) _ ltac:(rewrite p4_eq;lia) B). lia.
Qed.
Definition atOdd q s G := psi (FO q tE) s-Z.of_N G-p4 (S q)+4*Z.of_nat q+9.
Definition middle q I := p4 q<=2*I /\ I<=2*p4 q.
End lin3e233_middle.

Module lin3e233_word.
Import lin3t_round lin3b1_jump lin3e82_word lin3e17_any lin3e15_psi lin3e190_merge lin3e233_middle lin3e213_contact lin3e196_contact lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition firstOdd (q:nat) I : sst := (K1,[0%nat],q,I).
(* Since the gap only lowers the value, the middle interval already
   puts the original index in the upper region. Expose the register
   right there, preserving the actual gap and the total mass. *)
Theorem odd_register q j G l n r : (5<=q)%nat ->
 (j<=2*LpN q)%N -> middle q (atOdd q j G) ->
 holding (firstOdd q (atOdd q j G)) (mass (FO q t1) j n (N.to_nat G)) l r
   (scene (FO q t1) j l n (N.to_nat G) r).
Proof.
 intros Q J (L & _).
 pose proof (lin3e38_lvk.p4_lin q Q) as V. unfold atOdd in L. rewrite !p4_eq in L.
 destruct (upper_register q j J ltac:(rewrite Nat2Z.inj_succ,Z.pow_succ_r in L |- * by lia;lia)) as (W & NE & T & A & C).
 exists W,G,n. split.
 - split;[exact NE|]. split;[exact T|]. split;[reflexivity|].
   unfold Eh,atOdd. change (hv [0%nat]) with 0. rewrite p4_eq. lia.
 - split.
   + unfold mass,cellsFN. cbn [phiFN fst snd]. rewrite <-C. reflexivity.
   + unfold scene. cbn [phiFN fst snd]. rewrite <-C. reflexivity.
Qed.
End lin3e233_word.

Module lin3e233_mark.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales3 (q p:nat) := (10<=p /\ p+6<=q /\ q+2<=3*p)%nat.
End lin3e233_mark.

Module lin3e271_full.
Import lin3e9_unit lin3e9_inv lin3e41_tow lin3e227_upper lin3e27_merge lin3e229_hit.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Definition middleFee P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P)).
Definition train_cost P b c := Z.to_N (gz (middleFee P b)+4*c-KR P-tollL P).
Lemma train_price d b c :
 LvD d -> 0<=b -> 0<=c ->
 Z.of_N (train_cost (dP d) b c)=hitCost (dP d) b c.
Proof.
 intros ((R & _) & _) B C. set (P:=dP d) in *.
 destruct (lin3e38_lvk.costs_R P R) as (Kp & Up & A). fold (tollL P) in Up,A.
 unfold train_cost,middleFee,gz,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Local Opaque KR tollL OGc hitCost train_cost.
End lin3e271_full.

Module lin3e227_start.
Import lin3e227_upper.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition zStart ka y := zone ka (startL (N.of_nat (y-2))).
End lin3e227_start.

Module lin3e365_middle.
Import lin3e35_kap lin3e36_res lin3e20_zone lin3e222_guard lin3e222_child lin3e222_values lin3e213_pair lin3e232_high lin3e233_middle lin3e223_place
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem child_middle ka i j w s n e G : (3<=ka)%nat ->
 childNumbers ka i j w s n e ->
 0<childTest ka i j w -> 4*childTest ka i j w<=p4 (sizeM ka) ->
 Z.of_N G<=p4 (sizeM ka)*p4 (sizeM ka) ->
 let q:=above ka in
 middle q (atOdd q s G).
Proof.
 intros K (_ & Fe & E & _) A B D q. set (p:=PK ka) in *.
 assert (R:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 unfold childTest in A,B. unfold sizeM in B.
 replace (PEof (PK ka)) with (2*S p+2)%nat in B by (unfold PEof,p;lia).
 pose proof (high_region p (psiIn ka i j-(Z.of_nat w-4)) R B) as T.
 pose proof (high_ceiling p (psiIn ka i j-(Z.of_nat w-4)) (Z.lt_le_incl _ _ A)) as U.
 unfold childPsi15,childWidth in E. fold p q in E.
 assert (Q:S (Pnx p)=q) by (unfold q,p;rewrite upperSize;reflexivity).
 rewrite Q in T,U.
 assert (M:p4 q=4*(p4 (sizeM ka)*p4 (sizeM ka))).
 { replace q with (S (sizeM ka+sizeM ka)) by (unfold q,above,childWidth,sizeM,PEof;lia).
   rewrite fourS,p4plus. reflexivity. }
 assert (L:(5<=q)%nat) by (unfold q,above,childWidth;lia).
 pose proof (lin3e38_lvk.p4_lin q L) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite fourS. assert (Q':Z.of_nat (above ka)=Z.of_nat q) by reflexivity. clear - T U D M L V E Fe Q'. lia.
Qed.
End lin3e365_middle.
