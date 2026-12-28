(* 22 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e101_to_i18_meter e112_to_e216_room e121_to_e202_path
 e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e201_to_e203_parent e210_to_e690_price e21_to_e196_balance
 e221_to_e308_gate e25_to_e67_next e27_to_e38_up e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow
 e50_to_e87_run e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e225_path.
Import lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e213_train lin3e218_return lin3d31_death lin3d0_closure lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition childP n := S (depth n).
Lemma funded n g : (196*p4 (depth n)<=Z.of_nat g)%Z ->
 4<=g /\ (10*Z.of_N (LpN (childP n))<=Z.of_nat g)%Z.
Proof.
 intro Y. pose proof (four_pos (depth n)).
 pose proof (lin3e17_law.LpN_Z (childP n)) as D.
 unfold childP in D |- *. rewrite <-p4_eq,!fourS in D. lia.
Qed.
Definition highReturn p l m W h r :=
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> [S0]^^h *> r)).
End lin3e225_path.

Module lin3e226_space.
Import lin3e213_contact lin3e38_lvk lin3e20_zone lin3e213_pair lin3e203_parent lin3e216_five lin3e217_train lin3e218_return lin3e221_loop lin3e223_place
 lin3e224_cross lin3e225_path lin3e226_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition exitSize n := trainExit (qHigh (level n)) (childP n).
Lemma exit_scale n :
 10<=childP n /\ childP n+4<=qHigh (level n)<=2*depth n+4 /\
 depth n<=exitSize n<=3*depth n+7.
Proof.
 destruct (older_sizes n) as (T & _).
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X).
 unfold exitSize,trainExit,childP,qHigh,level,upperP,Pnx,depth,height,sizeM,PEof in *.
 unfold sizeV in *. lia.
Qed.
Lemma parent_range n D :
 let q:=qHigh (level n) in (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 spanOK q (childP n) (value q D).
Proof.
 intros q B.
 destruct (exit_scale n) as (A & H & _). fold q in H.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (base_range q).
 unfold spanOK,value,childP in *. lia.
Qed.
End lin3e226_space.

Module lin3e227_room.
Import lin3e35_kap lin3e38_sz lin3e42_fast lin3e42_e3 lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma large_B0 P M G : RegA P -> 4*M<=4^Z.of_nat P ->
 2048*(p4 P*p4 P)<=Z.of_N G -> B0of P M<=Z.of_N G.
Proof.
 intros A B F. rewrite p4_eq in F.
 pose proof (proj1 A) as H.
 pose proof (A_big _ H) as Q. pose proof (L_A _ H) as L.
 set (a:=4^Z.of_nat P) in *.
 pose proof (pos_room P M (Z.to_N (1024*(a*a))) A B
    ltac:(fold a;rewrite Z2N.id by nia;lia)) as E.
 rewrite Z2N.id in E by nia.
 unfold B0of. rewrite (KR_R _ H),(UoN_R _ H),(KdC_R _ H). nia.
Qed.
End lin3e227_room.

Module lin3e229_hit.
Import lin3e27_merge lin3e9_unit lin3e35_wok lin3e38_sz lin3e38_k2 lin3e227_upper lin3e37_winc.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition hitCost P b c :=
 (128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true-4+4*c-KR P-tollL P.
Definition hitValue P d g :=
 128*4^Z.of_nat P*d+PEc (S P) (KR P) true-(g-4)+(4*Z.of_nat (2*S P+2)+8).
Definition hitY P b c d :=
 4^Z.of_nat P*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c.
Lemma hit_closed P b c d : RegSz P ->
 hitValue P d (hitCost P b c)=hitY P b c d.
Proof.
 intro H. unfold hitValue,hitCost,tollL,hitY.
 pose proof (EzR _ H). nia.
Qed.
Lemma hit_band P b c d :
 RegSz P -> 0<=b<=d -> 0<=c -> 4*c<=4^Z.of_nat P -> 4*d<=4^Z.of_nat P ->
 0<=hitY P b c d /\ 2*hitY P b c d<=5*4^Z.of_nat (2*S P+2).
Proof.
 intros R B C T D. pose proof (A_big _ R). pose proof (n_A _ R).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 unfold hitY. pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
End lin3e229_hit.

Module lin3e229_test.
Import lin3e27_merge lin3e9_unit lin3e9_inv lin3e38_sz lin3e223_place lin3e38_fin lin3e227_upper lin3e229_hit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma priced_gap ka b c :
 (3<=ka)%nat -> 0<=b -> 0<=c ->
 let P:=upperP ka in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.of_N (Z.to_N (gz G+4*c-KR P-tollL P))=hitCost P b c.
Proof.
 intros K B C P G. pose proof (lvg2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _).
 fold (tollL P) in A,D.
 unfold gz,G,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
End lin3e229_test.

Module lin3e230_cost.
Import lin3e35_cst lin3e9_unit lin3e27_law lin3e42_fast lin3e34_tr lin3e227_room lin3e227_upper lin3e39_sz lin3e35_hcr lin3e30_e2c lin3e36_deb lin3e19_cert
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition thirdGap (P:nat) (gf:N) :=
 Z.of_N gf-Z.of_nat (debc (2*P+3))-U16' P.
Lemma cost_child P : RegA P ->
 debB (2*P+3)=true /\ 0<=U16' P /\
 Z.of_nat (debc (2*P+3))+U16' P<=1024*(p4 P*p4 P).
Proof.
 intros (R & C & _).
 split;[apply debB_all;lia|]. split;[rewrite U16'_fast;apply hu16c_gen;lia|].
 rewrite (ccU_R _ R C), p4_eq.
 pose proof (pow4_L (2*P+3)) as H.
 replace (Z.of_nat (S (2*P+3))) with (Z.of_nat P+Z.of_nat P+4) in H by lia.
 rewrite !Z.pow_add_r in H by lia. change (4^4) with 256 in H. nia.
Qed.
Lemma cost_merge P b : RegA P -> 4*b<=4^Z.of_nat P ->
 KR P + tollL P + 8 + MRof P b<=2048*(p4 P*p4 P).
Proof.
 intros R B. set (S0':=2048*(p4 P*p4 P)).
 assert (A:0<=S0') by (unfold S0';nia).
 pose proof (large_B0 P b (Z.to_N S0') R B ltac:(rewrite Z2N.id by lia;exact (Z.le_refl _))) as H.
 rewrite Z2N.id in H by exact A. unfold B0of in H. fold (tollL P) in H. lia.
Qed.
End lin3e230_cost.

Module lin3e230_enter.
Import lin3m2_ahalf lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3e20_zone lin3e20_asc lin3e9_inv lin3m3_child lin3e20_carry lin3e27_law
 lin3d0_closure lin3e19_cert lin3e230_cost lin3e17_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition upAt P l s n G r :=
 cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> r).
Theorem enter_child P s n G Gs g gf Bs s1 n1 Ge rhoE nE ct s2 inc :
 1<=P -> Crosses P s n G Gs Bs s1 n1 Ge ->
 merges P s1 n1 Ge rhoE nE -> (4100<=g)%N ->
 childChk (2*P+3) rhoE (g-4) ct=Some (S (Pnx P),s2,4%nat,inc,debc (2*P+3)) ->
 (0<=thirdGap P gf)%Z -> (0<=U16' P)%Z ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros H (_ & _ & R) EM Hg HC Hy HU l Rt.
 pose proof (proj2 EM g (ls l (btoks Bs)) (WOv (PEof P) *> [S0]^^(N.to_nat gf) *> den Rt 0inf) Hg) as W.
 unfold upAt,denZ. cbn [runsZ]. rewrite trailRuns_den,denA_some by exact H.
 unfold runsB. rewrite sRuns_den,lin3d40_bridge.den_cons1.
 eapply evstep_progress_trans;[apply R|]. eapply progress_trans;[exact W|].
 rewrite lin3d31_orbit.phiO_N.
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia).
 apply (carry_run _ _ _ _ _ _ _ _ _ _ _ _ _ HC HU).
 pose proof (Z2N.id _ Hy). unfold thirdGap,U16' in *. lia.
Qed.
End lin3e230_enter.

Module lin3e230_tight.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e27_merge lin3e9_unit lin3e9_inv lin3m2_ahalf lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition frozen P y a b :=
 let g:=Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P) in
 Z.to_N (Z.of_N g-4-(128*4^Z.of_nat P*b+PEc (S P) (KR P) true-psi (FE (2*S P+2) tE) 0)
    -Z.of_nat (cOv (2*S P+2))).
Lemma no_loss z : z<=Z.of_N (Z.to_N z).
Proof. destruct (Z_le_dec 0 z);[rewrite Z2N.id by lia;lia|lia]. Qed.
Local Opaque KR PEc cOv tollL psi.
End lin3e230_tight.

Module lin3e230_fire.
Import lin3r_rules lin3e20_zone lin3e223_place.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition third ka := S (Pnx (upperP ka)).
End lin3e230_fire.

Module lin3e232_psi.
Import lin3e38_lvk lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma psi_lower P a :
 (3<=P)%nat ->
 2*(a+(4*Z.of_nat (2*S P+2)+8))<=5*p4 (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*(CD P-30*FF (2*P+3)*a).
Proof.
 intros H B. unfold CD,FF.
 rewrite !p4_eq in *.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,Nat2Z.inj_add,!Z.pow_succ_r,Z.pow_add_r by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q;lia)).
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 set (x:=4^Z.of_nat q) in *.
 assert (L:2*a<=5*x) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) L).
 nia.
Qed.
End lin3e232_psi.

Module lin3e232_upper.
Import lin3e9_unit lin3e9_inv lin3e38_sz lin3e223_place lin3e38_fin lin3e42_fast lin3e227_upper lin3e39_sz lin3e230_cost lin3e230_tight lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cap_z x z : 0<=z -> x<=z -> Z.of_N (Z.to_N x)<=z.
Proof.
 intros A B. destruct (Z_le_dec 0 x) as [H|H];[rewrite Z2N.id by exact H;exact B|].
 assert (Z.to_N x=0%N) by lia. rewrite H0. exact A.
Qed.
Lemma frozen_upper ka y a b : (3<=ka)%nat ->
 4*a<=4^Z.of_nat (upperP ka) -> 0<=b ->
 let P:=upperP ka in
 thirdGap P (frozen P y a b)<=Z.of_nat y+32*p4 P.
Proof.
 intros K B C P. fold P in B.
 pose proof (regA_PL ka 1 K) as H. change (RegA P) in H.
 destruct (cost_child _ H) as (_ & V & _). destruct H as (R & S0a & _).
 pose proof (lvg2_K ka K) as F. fold (upperP ka) in F. fold P in F.
 destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & D & _).
 fold (tollL P) in O,D.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (OGPE_R _ R) as E.
 pose proof (psiE0_R _ R S0a) as T.
 assert (G: Z.of_N (Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P))<=Z.of_nat y+4^Z.of_nat P).
 { apply cap_z;unfold gz;lia. }
 rewrite p4_eq. unfold thirdGap.
 assert (M:Z.of_N (frozen P y a b)<=Z.of_nat y+32*4^Z.of_nat P).
 { unfold frozen. apply cap_z;lia. }
 lia.
Qed.
End lin3e232_upper.

Module lin3e233_pass.
Import Individual62 lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e17_val lin3e51_sweepv lin3e116_abs.
Local Open Scope nat_scope.
Definition lastObj p b := OA (dtsN (S (S p))) (N.of_nat b).
Lemma tail_any p b r : mk6 *> lin3e197_span.behind (S (S p)) b r=objsV [lastObj p b] r.
Proof.
 unfold lin3e197_span.behind,lastObj.
 replace (S (S p)-1) with (S p) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S p)). cbn [List.map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S p)))) with (6*Lp (S p)) by lia.
 reflexivity.
Qed.
End lin3e233_pass.

Module lin3e232_high.
Import lin3e38_lvk lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_region P a :
 (5<=P)%nat ->
 4*(a+(4*Z.of_nat (2*S P+2)+8))<=p4 (2*S P+2) ->
 15*5*p4 (S (Pnx P))<=CD P-30*FF (2*P+3)*a.
Proof.
 intros H B. unfold CD,FF. rewrite !p4_eq in *.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,Nat2Z.inj_add,!Z.pow_succ_r,Z.pow_add_r by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q;lia)).
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 set (x:=4^Z.of_nat q) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) B).
 nia.
Qed.
End lin3e232_high.

Module lin3e233_middle.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_ceiling P a :
 0<=a+(4*Z.of_nat (2*S P+2)+8) ->
 CD P-30*FF (2*P+3)*a<=88*p4 (S (Pnx P)).
Proof.
 intros B. unfold CD,FF. rewrite p4_eq.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ, (Nat2Z.inj_add q q),!Z.pow_succ_r,Z.pow_add_r by lia.
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 pose proof (Z.pow_nonneg 4 (Z.of_nat q) ltac:(lia)).
 pose proof (Z.mul_nonneg_nonneg _ _ H0 B). nia.
Qed.
Definition atOdd q s G := psi (FO q tE) s-Z.of_N G-p4 (S q)+4*Z.of_nat q+9.
Definition middle q I := p4 q<=2*I /\ I<=2*p4 q.
End lin3e233_middle.

Module lin3e233_word.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e82_word lin3e17_any lin3e15_psi lin3r20_jumpc lin3e190_merge lin3e136_gap lin3e38_lvk lin3e213_train
 lin3e9_unit lin3e16_turn lin3e233_middle lin3e213_contact lin3e196_contact lin3e122_dig lin3e65_child lin3e93_sweep.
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
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold atOdd in L. rewrite fourS in L.
 assert (H:(N.to_nat j<=2*Lp q)%nat).
 { change (j<=2*LpN q)%N in J. rewrite LpN_eq in J. lia. }
 destruct (upper_region q _ H ltac:(rewrite UO_psi by exact H;rewrite N2Nat.id,<-p4_eq,fourS;lia))
   as (W & R & T & X & A).
 apply (f_equal N.of_nat) in A. rewrite !N2Nat.id in A.
 destruct (identify [0%nat] q t1 W eq_refl R T X (or_intror eq_refl)) as (_ & _ & C & M).
 change (phiFN (FO q t1) (stOf q true (idx W))=((2%nat::[0%nat])++dg W++[0%nat],t1)) in C.
 rewrite A in C.
 change (psi (FO q t1) (stOf q true (idx W))=Ew W+lin3e190_merge.bias [0%nat] q t1) in M.
 rewrite A,psi_t1 in M. unfold lin3e190_merge.bias in M.
 change (psi (FO q tE) j-1=Ew W+lin3r20_jumpc.Kc (FO q t1) (regN true)) in M.
 rewrite Kc_hb,<-p4_eq in M.
 exists W,G,n. split.
 - split;[intro Z0;rewrite Z0 in T;cbn in T;lia|]. split;[exact T|]. split;[reflexivity|].
   unfold Eh,atOdd. change (hv [0%nat]) with 0. lia.
 - split.
   + unfold mass,cellsFN. rewrite C. reflexivity.
   + unfold scene. rewrite C. unfold cfgS,firstOdd. rewrite cfgK_P by discriminate. reflexivity.
Qed.
End lin3e233_word.

Module lin3e233_mark.
Import lin3e38_lvk lin3e213_train lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales3 (q p:nat) := (10<=p /\ p+4<=q /\ q+2<=3*p)%nat.
Lemma spread3 q p : scales3 q p ->
 100*Z.of_nat p<=p4 p /\ 100*Z.of_nat q<=p4 q /\ 256*p4 p<=p4 q.
Proof.
 intros (H & E).
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as J.
 rewrite !fourS in J. split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|].
 split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|lia].
Qed.
End lin3e233_mark.

Module lin3e271_full.
Import lin3e9_unit lin3e9_inv lin3e41_tow lin3e227_upper lin3e27_merge lin3e229_hit.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Definition train_cost P b c :=
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.to_N (gz G+4*c-KR P-tollL P).
Lemma train_price d b c :
 LvD d -> 0<=b -> 0<=c ->
 Z.of_N (train_cost (dP d) b c)=hitCost (dP d) b c.
Proof.
 intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & D & _) B C.
 set (P:=dP d) in *. fold (tollL P) in A,D.
 unfold train_cost,gz,hitCost. rewrite (Z2N.id ((128*4^Z.of_nat P+1)*b+_)) by lia.
 apply Z2N.id. lia.
Qed.
Local Opaque KR tollL OGc hitCost train_cost.
End lin3e271_full.

Module lin3e306_cross.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge lin3e20_zone.
Local Open Scope Z_scope.
Definition six_gap P := (6*lin3e0_fastphi.LpF P)%N.
Definition merge_values P r rho m :=
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) true /\
 psi (FE (PEof P) tE) rho=128*4^Z.of_nat P*r+PEc (S P) (KR P) true.
End lin3e306_cross.

Module lin3e227_start.
Import lin3c3_marker lin3e226_space lin3e227_upper.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tailAt n b r := mk6 *> lin3e197_span.behind (exitSize n) b r.
Definition zStart ka y := zone ka (startL (N.of_nat (y-2))).
End lin3e227_start.

Module lin3e513_tight.
Import lin3e229_hit lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma tight_hit P b c x : RegSz P -> 0<=b -> 0<=c -> 4*x<=4^Z.of_nat P ->
 4*hitY P b c x<=p4 (2*S P+2).
Proof.
 intros R B C D. rewrite p4_eq. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
End lin3e513_tight.

Module lin3e365_middle.
Import Individual62 lin3t_round lin3e35_kap lin3e36_res lin3e38_lvk lin3e213_train lin3e214_end lin3e20_zone lin3e222_guard lin3e222_child lin3e222_values
 lin3e213_pair lin3e232_high lin3e233_middle lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem child_middle ka i j w s n G : (3<=ka)%nat ->
 childNumbers ka i j w s n ->
 0<childTest ka i j w -> 4*childTest ka i j w<=p4 (sizeM ka) ->
 Z.of_N G<=p4 (sizeM ka)*p4 (sizeM ka) ->
 let q:=above ka in
 middle q (atOdd q s G).
Proof.
 intros K (_ & E & _) A B D q. set (p:=PK ka) in *.
 assert (R:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 unfold childTest in A,B. unfold sizeM in B.
 replace (PEof (PK ka)) with (2*S p+2)%nat in B by (unfold PEof,p;lia).
 pose proof (high_region p (psiIn ka i j-(Z.of_nat w-4)) R B) as T.
 pose proof (high_ceiling p (psiIn ka i j-(Z.of_nat w-4)) (Z.lt_le_incl _ _ A)) as U.
 unfold childPsi15,childWidth in E. fold p q in E. rewrite <-E in T,U.
 assert (Q:S (Pnx p)=q) by (unfold q,p;rewrite upperSize;reflexivity).
 rewrite Q in T,U.
 assert (M:p4 q=4*(p4 (sizeM ka)*p4 (sizeM ka))).
 { replace q with (S (sizeM ka+sizeM ka)) by (unfold q,above,childWidth,sizeM,PEof;lia).
   rewrite fourS,p4plus. reflexivity. }
 assert (L:(5<=q)%nat) by (unfold q,above,childWidth;lia).
 pose proof (lin3e38_lvk.p4_lin q L) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite fourS. clear - T U D M L V. lia.
Qed.
End lin3e365_middle.

Module lin3e226_exit.
Import lin3r_round lin3e226_space.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stackExit n l y b r :=
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind (exitSize n) b r).
End lin3e226_exit.
