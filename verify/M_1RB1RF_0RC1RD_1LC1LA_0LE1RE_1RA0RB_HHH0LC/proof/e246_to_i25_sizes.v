(* 31 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d31_to_e16_pi e106_to_e194_cut e126_to_e402_gate e12_to_e17_bval e17_to_f74_low
 e184_to_e227_upper e197_bounds_to_dash e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e213_to_e221_partial e224_to_e483_uniform
 e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land e234_to_h08_back e239_to_e506_start
 e261_to_e355_merge e272_to_e501_sheet e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e38_to_e579_speed e39_to_e365_tight
 e39_to_e523_paid e39_to_w08_pow e40_to_e108_tow e503_to_e538_tests e51_to_e111_item e84_to_zq_form e93_to_e612_life e98_to_e240_wake m1_to_m2_reent.
From L3 Require lin3e476_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e246_mass.
Import lin3b1_jump lin3e38_lvk lin3e236_deposit lin3e238_guard lin3e238_cross lin3e239_band lin3e239_edge lin3e213_train lin3e136_gap lin3e216_room
 lin3e38_sz lin3e39_sz lin3e42_fast lin3e98_frz0 lin3e107_cfold lin3e93_sweep.
Local Open Scope Z_scope.
Lemma frozen_cells p : (10<=p)%nat -> Z.of_nat (length (fzBL p (Nfz p)))<=16*p4 p.
Proof.
 intro P. pose proof (frz_room0 p) as H.
 unfold fzBL. rewrite !length_app,flat_len,!lpow_length.
 cbn [rl rtl length] in H |- *.
 pose proof (p4_Lp p) as L. rewrite fourS in L.
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as R. rewrite <-p4_eq in R. lia.
Qed.
Lemma small_mass ka r h :
 (3<=ka)%nat -> allows3 ka r -> 2*Z.of_nat h<=p4 (even4 ka) ->
 Z.of_nat (mass4 ka r h)<=p4 (even4 ka).
Proof.
 intros K C B. destruct (allows_range _ _ C) as (R & A).
 set (P:=front3 ka) in *.
 assert (H:RegSz P) by exact (proj1 (regA_PL ka 2 K)).
 pose proof (L_A P H). pose proof (n_A P H). pose proof (A_big P H).
 pose proof (OGPE_R P H).
 assert (G:4^Z.of_nat P*64<=p4 (even4 ka)).
 { rewrite <-p4_eq. pose proof (compare_p4 (S (S (S P))) (even4 ka)
     ltac:(unfold even4,P;lia)) as U. rewrite !fourS in U. lia. }
 unfold mass4. fold P. rewrite Z2Nat.id by lia. lia.
Qed.
End lin3e246_mass.

Module lin3e246_credit.
Import lin3e236_deposit lin3e238_guard lin3e238_cross lin3e239_band lin3e239_edge lin3e240_guard lin3e240_size lin3e241_size lin3e242_limit
 lin3e242_fall lin3e221_loop lin3e213_train lin3e213_contact lin3e216_room lin3e246_mass lin3e93_sweep.
Local Open Scope Z_scope.
Lemma credit_upper q p D B : scales4 q p -> within4 q (value q D) ->
 Z.of_nat B<=p4 q -> credit4 q p D B<=10*p4 (finalSize q p).
Proof.
 intros S0a W C.
 pose proof (proj2 (ending_bounds _ _ _ S0a W)) as T.
 pose proof (frozen_cells p (proj1 S0a)) as U.
 pose proof (proj1 (proj2 (wake_space q p S0a))) as V.
 pose proof (compare_p4 (S q) (finalSize q p) ltac:(unfold finalSize;lia)) as G.
 rewrite fourS in G. unfold credit4. rewrite fourS. lia.
Qed.
Theorem returned_upper n r h :
 let ka:=level n in let q:=even4 ka in let p:=depositSize n in
 allows3 ka r -> 2*Z.of_nat h<=p4 q ->
 credit4 q p (debt4 ka r h) (mass4 ka r h)<=10*p4 (odd4 n).
Proof.
 intros ka q p F B.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 pose proof (fourth_scale n) as S0a. fold ka q p in S0a.
 destruct (band4 _ _ _ K F B) as (T & U).
 apply credit_upper;[exact S0a| |exact (small_mass _ _ _ K F B)].
 apply wake_band;[unfold scales4 in S0a;lia|exact T|exact U].
Qed.
End lin3e246_credit.

Module lin3e257_jump.
Import lin3e41_tow lin3e27_geo lin3e257_exit lin3e39_link lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition affineAt d r j :=
 let l:=dlam d in let k:=dkap d in
 ((l^Z.of_nat j*vL l k r-k)/(l-1))%Z.
Lemma balance_index d r v j : (2<=dlam d)%Z ->
 fst (atR d j (r,v))=affineAt d r j.
Proof.
 intro L. unfold affineAt. symmetry. apply exact_quotient;[lia|].
 assert (E:vL (dlam d) (dkap d) (fst (atR d j (r,v)))=
           (dlam d^Z.of_nat j*vL (dlam d) (dkap d) r)%Z).
 { induction j as [|j IH].
   - rewrite Nat2Z.inj_0,Z.pow_0_r,Z.mul_1_l. reflexivity.
   - change (fst (atR d (S j) (r,v))) with
       (scG (dlam d) (dkap d) (fst (atR d j (r,v)))).
     rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 rewrite <-E. unfold vL. ring.
Qed.
Definition startAt d r v j : input :=
 (affineAt d r j,stub (markers v+added (phaseR v) j) ((phaseR v+j) mod 4)).
Definition jumpR d r v j :=
 if j <? 6 then atR d j (r,v) else atR d 6 (startAt d r v (j-6)).
Lemma shape_exact z :
 shapeR z=(fst z,stub (markers (snd z)) (phaseR (snd z))).
Proof. destruct z as [r [[[n G] [a|]] [b|]]];reflexivity. Qed.
Theorem jump_exact d r v j : (2<=dlam d)%Z ->
 jumpR d r v j=atR d j (r,v).
Proof.
 intro L. unfold jumpR. destruct (j <? 6) eqn:J;[reflexivity|].
 apply Nat.ltb_ge in J. unfold startAt.
 rewrite <-(balance_index d r v _ L),<-(markers_at d r v _),<-(phase_at d r v _).
 rewrite <-shape_exact,forget_six.
 replace j with (6+(j-6)) at 2 by lia. reflexivity.
Qed.
End lin3e257_jump.

Module lin3e274_return.
Import lin3e34_tr lin3e227_room lin3e229_hit lin3e232_psi lin3e237_value lin3e39_sz lin3e42_fast lin3e257_div lin3e16_child lin3e20_zone
 lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Lemma price_floor P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*price3 P x g.
Proof.
 intros ((J & _) & _) L. unfold hitValue in L.
 exact (psi_lower P _ ltac:(lia) ltac:(rewrite p4_eq;exact L)).
Qed.
Lemma yield_floor P x g : RegA P -> 0<=x ->
 price3 P x g<=yield3 P x g.
Proof.
 intros (R & _ & R') H. unfold yield3.
 pose proof (OGPE_R P R) as T.
 assert (U:0<FF (pc3 P)) by (unfold FF;apply Z.pow_pos_nonneg;lia).
 set (s:=128*4^Z.of_nat P) in *.
 rewrite Z.mul_add_distr_r,Z.mul_1_l. lia.
Qed.
Lemma next_scale P :
 4096*(p4 P*p4 P)<=p4 (S (Pnx P)).
Proof.
 assert (L:(P+P+6<=S (Pnx P))%nat) by (unfold Pnx;lia).
 pose proof (compare_p4 _ _ L) as V. rewrite !p4plus in V.
 change (p4 6) with 4096 in V. lia.
Qed.
Theorem return_reserve P M x g :
 RegA P -> 4*M<=4^Z.of_nat P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 2<=token P x g /\ B0of P M<=token P x g-2.
Proof.
 intros R B H U.
 pose proof (price_floor _ _ _ R U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (next_scale P) as S0. pose proof (four_pos (S (Pnx P))) as D.
 assert (A:2<=token P x g) by lia. split;[exact A|].
 rewrite <- (Z2N.id (token P x g-2) ltac:(lia)).
 apply large_B0;[exact R|exact B|]. rewrite Z2N.id by lia. lia.
Qed.
End lin3e274_return.

Module lin3e287_single.
Import lin3e9_inv lin3e27_geo lin3e41_tow lin3e38_up lin3e34_tr lin3e39_link lin3e257_gate lin3e257_budget lin3e257_link lin3e257_full
 lin3e258_forecast lin3e257_free lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e263_tick lin3e273_local lin3e282_row lin3e280_gap
 lin3e281_clear lin3e27_cert.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma scaled_first d s r post :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 begins post r -> Firstd d (scaleR d r) (rsOf post).
Proof.
 intros D C H F Head. pose proof (input_nonneg d s r D H F) as N.
 change (0<=vL (dlam d) (dkap d) r) in N.
 destruct F as (A & B & X). pose proof (proj1 (proj2 D)) as L.
 split;[exact (res_affL _ _ _ _ _ (mZ_pos _) A C)|].
 split;[unfold scaleR,scG;unfold vL in N;lia|].
 unfold begins in Head. destruct (rsOf post).
 - unfold scaleR. rewrite vL_scG. nia.
 - rewrite Head. reflexivity.
Qed.
Local Open Scope nat_scope.
Local Opaque payable forecast outR lin3e257_div.token lin3e9_unit.KR lin3e230_cost.thirdGap.
Theorem single_row d e s r u mode Q :
 LvD d -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 payable d r (brief s) ->
 (fullAt Q=true -> forecast d r (brief s)=u) /\
 exists post, InvLd d post /\ Firstd d (scaleR d r) (rsOf post) /\
   betweenD d e post (if fullAt Q then scaleR e u else u) /\
   brief post=localNext d r (brief s).
Proof.
 intros D K J T F B A P.
 assert (Init:initialD d e s ([],0%N,None,None) u) by exact (conj B I).
 destruct (fullAt Q) eqn:C.
 - destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   split;[intro;exact (paid_forecast _ _ _ _ _ _ _ _ _ D J T F Init P)|].
   destruct (paid_room _ _ _ _ _ _ D T F P) as (R & E & Funds & _ & Cap).
   set (st:=(rs,G,Some g,Some gf):lst) in *.
   destruct (row_link d r st (coin d r st) D T F R Cap) as (T1 & Hd).
   pose proof (proj2 (routed d e rs G g gf _ r _ D J Init F R
      (proj1 (proj2 (proj2 Funds))))) as Link. rewrite E in Link.
   exists (empty_row d r st (coin d r st)). split;[exact T1|].
   split;[exact (scaled_first _ _ _ _ D K T F Hd)|].
   split;[exact (Link T1)|]. exact (reset_fields d r rs G g gf _ eq_refl).
 - split;[discriminate|].
   destruct (free_step d mode Q s r D T F A C (paid_free _ _ _ _ _ A C P))
     as (H & R & _).
   destruct (class_next d s r D K T F H R) as (L & X).
   exists (slot d r s). split;[exact L|]. split;[exact X|].
   split;[exact (proj1 (slot_initial _ _ _ _ _ _ Init F R H))|].
   exact (slot_next _ _ _ D T F H).
Qed.
End lin3e287_single.

Module lin3e287_orbit.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e257_forget lin3e259_index lin3e258_scale lin3e263_scheme lin3e263_rule lin3e273_local
 lin3e257_jump lin3e287_single.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma affine_zero d r : LvD d -> affineAt d r 0=r.
Proof.
 intro D. exact (eq_sym (balance_index d r (stub 0 0) 0 (proj1 (proj2 D)))).
Qed.
Lemma affine_next_i d r i : LvD d -> affineAt d r (S i)=scaleR d (affineAt d r i).
Proof.
 intro D. rewrite <-(balance_index d r (stub 0 0) (S i) (proj1 (proj2 D))),
    <-(balance_index d r (stub 0 0) i (proj1 (proj2 D))). reflexivity.
Qed.
Lemma quarter_date Q i :
 clockAt Q=0 -> clockAt (Q+i)=i mod 4.
Proof.
 unfold clockAt. intro C. rewrite Nat.add_mod by lia. rewrite C,Nat.add_0_l,Nat.mod_mod by lia. reflexivity.
Qed.
Lemma quarter_next e u Q i :
 LvD e -> clockAt Q=0 ->
 affineAt e u (S i/4)=
  if fullAt (Q+i) then scaleR e (affineAt e u (i/4)) else affineAt e u (i/4).
Proof.
 intros D C. unfold fullAt. rewrite quarter_date by exact C.
 pose proof (Nat.div_mod i 4 ltac:(lia)) as E.
 pose proof (Nat.mod_upper_bound i 4 ltac:(lia)) as B.
 destruct (Nat.eqb_spec (i mod 4) 3).
 - replace (S i/4) with (S (i/4));[exact (affine_next_i _ _ _ D)|].
   replace (S i) with (S (i/4)*4) by lia. rewrite Nat.div_mul by lia. reflexivity.
 - replace (S i) with (S (i mod 4)+i/4*4) by lia.
   rewrite Nat.div_add by lia. rewrite Nat.div_small by lia. reflexivity.
Qed.
Definition row_paid d r v q :=
 forall i,i<q -> let x:=atR d i (r,v) in payable d (fst x) (snd x).
Local Opaque localNext betweenD scaleR payable.
Theorem orbit d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> row_paid d r (brief s) q ->
 let x:=atR d q (r,brief s) in
 exists t, InvLd d t /\ Firstd d (fst x) (rsOf t) /\
 betweenD d e t (affineAt e u (q/4)) /\ dated mode (Q+q) (brief t) /\
 brief t=snd x.
Proof.
 intros D V K J H F B A C. induction q as [|q IH];intro G.
 - exists s. rewrite Nat.add_0_r. change (0/4) with 0. rewrite affine_zero by exact V.
   exact (conj H (conj F (conj B (conj A eq_refl)))).
 - destruct (IH (fun i L=>G i ltac:(lia))) as (t & T & R & U & Y & E).
   pose proof (G q (le_n _)) as P. cbv zeta in P. rewrite <-E in P.
   destruct (single_row _ _ _ _ _ _ _ D K J T R U Y P)
       as (_ & post & T1 & R1 & U1 & M).
   exists post. rewrite (quarter_next e u Q q V C). split;[exact T1|].
   split;[exact R1|]. split;[exact U1|]. rewrite M,E.
   split;[|reflexivity]. replace (Q+S q) with (Q+q+1) by lia.
   rewrite E in Y. apply dated_step. exact Y.
Qed.
End lin3e287_orbit.

Module lin3e287_limit.
Import lin3e41_tow lin3e257_gate lin3e257_forget lin3e273_local lin3e257_jump lin3e257_peak lin3e287_orbit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition collision d (x:input) :=
 let '(r,(n,G,a,b)):=x in
 match a,b with
 | Some g,Some gf=>funds d (outR d r n) g gf
 | _,_=>True
 end.
Definition prices d q r v :=
 (sizeTest d (jumpR d r v (4*q-1))<=dM d)%Z /\
 forall i,i<q -> collision d (jumpR d r v (4*i+3)).
Lemma pay_split d x :
 payable d (fst x) (snd x) <-> (sizeTest d x<=dM d)%Z /\ collision d x.
Proof. destruct x as [r [[[n G] a] b]];reflexivity. Qed.
Lemma at_collision d x :
 (phaseR (snd x)=3 -> collision d x) -> collision d x.
Proof. destruct x as [r [[[n G] [g|]] [gf|]]];intro H;try exact I;exact (H eq_refl). Qed.
Local Opaque sizeTest atR collision jumpR.
Theorem price_equiv d r v q :
 (2<=dlam d)%Z -> nonneg d (r,v) -> phaseR v=0 -> 0<q ->
 (row_paid d r v (4*q) <-> prices d q r v).
Proof.
 intros L B C P. unfold prices. rewrite jump_exact by exact L. split.
 - intro T. split.
   + exact (proj1 (proj1 (pay_split d _) (T (4*q-1) ltac:(lia)))).
   + intros i I0. rewrite jump_exact by exact L.
     exact (proj2 (proj1 (pay_split d _) (T (4*i+3) ltac:(lia)))).
 - intros [M H] i I0. apply pay_split. split.
   + exact (Z.le_trans _ _ _ (peak d (r,v) i (4*q-1) L B ltac:(lia)) M).
   + apply at_collision. rewrite phase_at,C,Nat.add_0_l. intro E.
     pose proof (Nat.div_mod i 4 ltac:(lia)).
     specialize (H (i/4) ltac:(lia)). rewrite jump_exact in H by exact L.
     replace (4*(i/4)+3) with i in H by lia. exact H.
Qed.
End lin3e287_limit.

Module lin3e288_lifts.
Import lin3e41_tow lin3e229_hit lin3e273_merge lin3e229_window lin3e9_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition baseY d := (-15*Z.of_nat (dP d)-26-5*dc d) mod mZ (dh d).
Definition gates d :=
 forall a,(a<4)%N ->
 gate (2*S (dP d)+2) (dkc d) (djc d) (dkk d)
   (Z.to_N (baseY d)+a*4^N.of_nat (S (dh d)))=true.
Lemma residueY d b c x :
 (S (dh d)<=dP d)%nat ->
 b mod mZ (dh d)=dc d -> c mod mZ (dh d)=dc d ->
 hitY (dP d) b c x mod mZ (dh d)=baseY d.
Proof.
 intros W B C. set (m:=mZ (dh d)) in *.
 assert (H:0<m) by apply mZ_pos.
 assert (E:4^Z.of_nat (dP d)=m*4^(Z.of_nat (dP d)-Z.of_nat (S (dh d)))).
 { unfold m,mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY. rewrite E.
 set (u:=4^(Z.of_nat (dP d)-Z.of_nat (S (dh d)))) in *.
 replace (m*u*(32+128*(x-b))-15*Z.of_nat (dP d)-26-b-4*c) with
  (-15*Z.of_nat (dP d)-26-5*dc d+
    (u*(32+128*(x-b))-b/m-4*(c/m))*m) by nia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma apply_gates d Y :
 djc d=S (dh d) -> 0<=Y -> gates d -> Y mod mZ (dh d)=baseY d ->
 gate (2*S (dP d)+2) (dkc d) (djc d) (dkk d)
   (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true.
Proof.
 intros J P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S (dh d))=Z.to_N (baseY d))%N).
 { rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S (dh d)))) with (N.of_nat (S (dh d))) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S (dh d)))%N (Z.to_N Y) _ ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 replace (S (djc d)) with (S (S (dh d))) by congruence.
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
End lin3e288_lifts.

Module lin3e288_reserve.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge lin3e257_div lin3e229_hit lin3e230_cost lin3e227_upper lin3e34_tr lin3e274_return
 lin3e42_fast lin3e216_room lin3e20_zone lin3m2_ahalf lin3e214_end lin3e213_train lin3e230_tight lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition rich P (G:N) := 4096*(p4 P*p4 P)<=Z.of_N G.
Lemma rich_return P x g :
 RegA P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 rich P (Z.to_N (token P x g)-2)%N.
Proof.
 intros R H U.
 pose proof (price_floor _ _ _ R U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (compare_p4 (P+P+7) (S (Pnx P)) ltac:(unfold Pnx;lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384 in D.
 pose proof (four_pos P) as F.
 assert (0<=p4 P*p4 P) by nia. unfold rich. lia.
Qed.
Definition hold P G a := Z.to_N (gz G+4*a-KR P-tollL P).
Definition save P G a b :=
 let q:=(2*S P+2)%nat in
 Z.to_N (Z.of_N (hold P G a)-4-(128*4^Z.of_nat P*b+PEc (S P) (KR P) true-
   psi (FE q tE) 0)-Z.of_nat (cOv q)).
Lemma rich_gap P G a b :
 RegA P -> rich P G -> 0<=a -> 4*b<=4^Z.of_nat P ->
 0<=thirdGap P (save P G a b).
Proof.
 intros D H A U.
 destruct (cost_child P D) as (_ & _ & C).
 pose proof (cost_merge _ _ D U) as M.
 unfold rich in H. unfold thirdGap,save,hold,gz. cbv zeta. unfold MRof in M.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 assert (0<=p4 P*p4 P) by (pose proof (four_pos P);nia). lia.
Qed.
End lin3e288_reserve.

Module lin3e288_class.
Import lin3e41_tow lin3e38_up lin3e257_exit lin3e257_budget lin3e259_shape lin3e229_hit lin3e40_lvg lin3e273_local lin3e257_peak lin3e257_gate
 lin3e274_return lin3e271_full lin3e42_fast lin3e9_inv lin3e288_reserve lin3e288_lifts.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition valid_exit d x := x mod mZ (dh d)=dc d /\ 0<=x<=dM d.
Definition regular d := RegA (dP d) /\ (S (dh d)<=dP d)%nat /\ djc d=S (dh d).
Lemma max_width d : LvD d -> 4*dM d<=4^Z.of_nat (dP d).
Proof.
 intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _). lia.
Qed.
Lemma valid_size d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 sizeTest d (r,brief s)<=dM d -> valid_exit d (sizeTest d (r,brief s)).
Proof.
 intros D H R. unfold sizeTest. cbn [fst snd]. rewrite marker_brief. intro T.
 pose proof (proj2 (scalar_room d s r D H R) T) as A.
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ D (rsOf s) r 4096%N
    (proj1 H) R A (N.le_refl _)) as (_ & _ & _ & _ & _ & C & B & _).
 unfold valid_exit,outR. rewrite <- (scalar_exit _ _ _ D H R).
 rewrite (newLv_eq _ _ eq_refl). split;[exact C|].
 pose proof (proj1 (proj2 (proj2 (proj2 D)))) as U. lia.
Qed.
Local Opaque hitValue train_cost hitCost lin3e273_merge.gate lin3e230_cost.thirdGap.
Theorem four_funds d G a b c x :
 LvD d -> regular d -> gates d -> rich (dP d) G -> 0<=a ->
 valid_exit d b -> valid_exit d c -> valid_exit d x -> b<=x ->
 funds d x (train_cost (dP d) b c) (save (dP d) G a b).
Proof.
 intros D (R & W & J) F T A [B B0] [C C0] [_ X] H.
 pose proof (max_width d D) as U.
 pose proof (train_price d b c D (proj1 B0) (proj1 C0)) as L.
 destruct (hit_band (dP d) b c x (proj1 R) (conj (proj1 B0) H) (proj1 C0)
    ltac:(clear - B C C0 U;lia) ltac:(clear - U X;lia)) as [P Y].
 pose proof (apply_gates d _ J P F (residueY d b c x W B C)) as K.
 rewrite <- (hit_closed _ _ _ _ (proj1 R)),<-L in P,Y,K.
 split;[exact (conj P (conj Y K))|]. split.
 - exact (rich_gap _ G a b R T A ltac:(clear - B B0 C C0 H U W X;lia)).
 - exact (return_reserve _ _ _ _ R U (proj1 X) Y).
Qed.
End lin3e288_class.

Module lin3e288_group.
Import lin3e41_tow lin3e257_budget lin3e257_forget lin3e257_peak lin3e287_limit lin3e42_fast lin3e288_reserve lin3e288_lifts lin3e288_class.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition loaded d (v:lin3e257_budget.fields) :=
 let '(_,G,_,_):=v in rich (dP d) G.
Local Opaque lin3e257_gate.outR lin3e9_unit.KR lin3e227_upper.tollL lin3e257_gate.scaleR lin3e257_div.token lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e273_merge.gate lin3r13_psi.psi.
Lemma reset_loaded d z :
 RegA (dP d) -> phaseR (snd z)=3 ->
 valid_exit d (sizeTest d z) -> collision d z ->
 loaded d (snd (moveR d z)).
Proof.
 destruct z as [r [[[n G] [g|]] [gf|]]];try discriminate.
 intros R _ [_ [B _]] [[_ [U _]] _]. exact (rich_return _ _ _ R B U).
Qed.
Lemma paid_group d z :
 LvD d -> regular d -> gates d -> phaseR (snd z)=0 -> loaded d (snd z) ->
 valid_exit d (sizeTest d z) ->
 valid_exit d (sizeTest d (moveR d z)) ->
 valid_exit d (sizeTest d (moveR d (moveR d z))) ->
 valid_exit d (sizeTest d (moveR d (moveR d (moveR d z)))) ->
 (sizeTest d (moveR d z)<=sizeTest d (moveR d (moveR d (moveR d z))))%Z ->
 collision d (moveR d (moveR d (moveR d z))).
Proof.
 destruct z as [r [[[n G] [g|]] [gf|]]];try discriminate.
 intros D W F _ T [_ [A _]] B C X H.
 pose proof (four_funds d G _ _ _ _ D W F T A B C X H) as P. cbn [collision moveR fst snd localNext]. cbn [moveR sizeTest markers localNext fst snd] in P. exact P.
Qed.
Lemma phase_zero d z i :
 phaseR (snd z)=0 -> phaseR (snd (atR d (4*i) z))=0.
Proof.
 destruct z as [r v]. intro B. cbn [snd] in B. rewrite phase_at,B,Nat.mul_comm,Nat.mod_add by lia. reflexivity.
Qed.
Local Opaque moveR valid_exit sizeTest loaded collision.
Theorem next_collision d z i :
 LvD d -> regular d -> gates d -> nonneg d z -> phaseR (snd z)=0 ->
 (forall j,j<=4*S i+3 -> valid_exit d (sizeTest d (atR d j z))) ->
 collision d (atR d (4*i+3) z) ->
 collision d (atR d (4*S i+3) z).
Proof.
 intros D W F N B V C.
 assert (T:phaseR (snd (atR d (4*i+3) z))=3).
 { destruct z as [r v]. cbn [snd] in B. rewrite phase_at,B,Nat.add_0_l,Nat.add_comm,Nat.mul_comm,Nat.mod_add by lia. reflexivity. }
 pose proof (reset_loaded _ _ (proj1 W) T (V (4*i+3) ltac:(lia)) C) as H.
 change (loaded d (snd (atR d (S (4*i+3)) z))) in H.
 replace (S (4*i+3)) with (4*S i) in H by lia.
 replace (4*S i+3) with (S (S (S (4*S i)))) by lia.
 exact (paid_group d _ D W F (phase_zero d z (S i) B) H
    (V (4*S i) ltac:(lia)) (V (S (4*S i)) ltac:(lia)) (V (S (S (4*S i))) ltac:(lia))
    (V (S (S (S (4*S i)))) ltac:(lia))
    (peak d z (S (4*S i)) (S (S (S (4*S i)))) (proj1 (proj2 D)) N ltac:(lia))).
Qed.
End lin3e288_group.

Module lin3e290_route.
Import lin3e41_tow lin3e39_link lin3e257_budget lin3e40_lvg lin3e257_gate lin3e34_tr lin3e288_class lin3e27_geo lin3e27_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma incoming_nonnegative d e s u :
 LvD e -> betweenD d e s u -> 0<=u.
Proof.
 intros (_ & _ & _ & L & _) (rs & G & _ & _ & (_ & _ & _ & U & _) & _).
 exact (Z.le_trans _ _ _ L U).
Qed.
Lemma last_monotone l k a :
 2<=l -> 0<=vL l k a -> rbG l k a<=rdG l k a.
Proof.
 intros L H. apply (vL_mono _ L k).
 unfold rbG,rdG,rcG. rewrite !vL_reG,vL_scG,vL_reG.
 assert (M:1<=muL l) by (unfold muL;lia).
 set (w:=vL l k a) in *. set (m:=muL l) in *.
 assert (P:0<=m*w) by nia.
 apply Z.mul_le_mono_nonneg_l;[lia|].
 assert (J:m*w<=l*(m*w)) by nia. nia.
Qed.
Lemma last_valid d rs r :
 LvD d -> TrGL (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs ->
 Firstd d r rs -> roomR d r (length rs) ->
 valid_exit d (last (newL (dP d) r rs) 0).
Proof.
 intros D H F C.
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ D rs r 4096%N H F C (N.le_refl _))
   as (_ & _ & _ & _ & _ & U & B & _).
 split;[exact U|]. pose proof (proj1 (proj2 (proj2 (proj2 D)))). lia.
Qed.
End lin3e290_route.

Module lin3e290_train.
Import lin3e41_tow lin3e41_cyc lin3e257_budget lin3e257_gate lin3e34_tr lin3e271_full lin3e288_class lin3e290_route.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3e27_merge.PEc lin3e27_merge.OGc newL lin3e39_link.rbG lin3e39_link.rdG.
Theorem linked_train d e rs G g gf u r :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=last (newL P r rs) 0 in
 LvD d -> betweenD d e s u -> Firstd d r rs -> roomR d r (length rs) ->
 exists b c, valid_exit d b /\ valid_exit d c /\ b<=x /\ g=train_cost P b c.
Proof.
 intros s P x D (xs & Y & H & N & _ & L) F R.
 unfold s in L.
 destruct L as [E|(a & Fa & Ca & [E|(b & Fb & Cb & [E|(c & Fc & Cc & E)])])].
 - discriminate.
 - unfold plS in E. discriminate.
 - unfold mgS in E. discriminate.
 - unfold plS in E.
   set (la:=newL P a xs) in *.
   set (lb:=newL P b la) in *.
   set (lc:=newL P c (removelast lb)) in *.
   injection E as Eq _ J _. change (rs=lc) in Eq. subst rs.
   destruct (cycG_vals _ _ _ _ _ _ _ _ _ _ _ D xs Y a b c r H N Fa Ca Fb Cb Fc Cc F R)
     as (_ & B & _ & _ & X & _ & _ & _ & Ia & Ib & _).
   exists (last lb 0),(last lc 0).
   split;[exact (last_valid d la b D (proj1 Ia) Fb Cb)|].
   split;[exact (last_valid d (removelast lb) c D (proj1 Ib) Fc Cc)|].
   split.
   + unfold x. fold P in B,X. fold la in B,X. fold lb in B,X. fold lc in X. rewrite B,X.
     apply last_monotone;[exact (proj1 (proj2 D))|].
     exact (Forall_last_ne _ 0 xs (proj2 (proj2 (proj2 (proj1 H)))) N).
   + exact J.
Qed.
End lin3e290_train.

Module lin3e290_scale.
Import lin3e41_tow lin3e41_fin lin3e39_link lin3e39_inst lin3e257_jump lin3e287_orbit lin3e257_gate lin3e27_geo lin3e243_affine lin3e244_cap
 lin3e40_l3.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma affine_value d r i :
 LvD d -> vL (dlam d) (dkap d) (affineAt d r i)=
 dlam d^Z.of_nat i*vL (dlam d) (dkap d) r.
Proof.
 intro D. induction i as [|i IH].
 - rewrite affine_zero by exact D. now rewrite Z.pow_0_r,Z.mul_1_l.
 - rewrite affine_next_i by exact D. unfold scaleR.
   rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma scale_room l k M n x :
 4<=l -> 0<=vL l k x ->
 l^Z.of_nat n*(l*vL l k x)<=vL l k M ->
 capL l (vL l k M) (vL l k x) n.
Proof.
 intros L P H. unfold capL.
 eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact H]].
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia.
 apply Z.le_trans with ((l*l)^Z.of_nat n*vL l k x).
 2:{ apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;nia|nia]. }
 apply Z.mul_le_mono_nonneg_r;[exact P|].
 apply Z.pow_le_mono_l. unfold muL. split;nia.
Qed.
Local Opaque kap3K kapT lamT vL.
Lemma middle_room ka a j w u i n :
 (3<=ka)%nat -> 0<=vL lam3 (kap3K ka) u ->
 shift3 ka (n+i) (scG lam3 (kap3K ka) u)<=M3K ka ->
 roomR (d3K ka a j w) (affineAt (d3K ka a j w) u i) n.
Proof.
 intros K V B. set (d:=d3K ka a j w).
 pose proof (proj1 (tow3_K ka a j w K)) as D.
 pose proof (affine_value d u i D) as T.
 pose proof (vL_mono' lam3 lam3_ge (kap3K ka) _ _ B) as H.
 rewrite shift_add in H.
 replace (shift3 ka i (scG lam3 (kap3K ka) u)) with
    (scG lam3 (kap3K ka) (shift3 ka i u)) in H by (unfold shift3;rewrite <-Nat.iter_succ_r;reflexivity).
 rewrite vL_scG in H.
 pose proof (shift_add ka 0 i u) as E. rewrite Nat.add_0_r in E.
 change (vL lam3 (kap3K ka) (shift3 ka i u)=lam3^Z.of_nat i*vL lam3 (kap3K ka) u) in E.
 unfold roomR,d in *. cbn [d3K dlam dkap dM] in T |- *.
 rewrite <-lam3_T,<-kap3K_T in T |- *.
 rewrite E,<-T in H.
 assert (L:4<=lam3) by (vm_compute;discriminate).
 apply (scale_room lam3 (kap3K ka) (M3K ka) n (affineAt (d3K ka a j w) u i) L).
 - rewrite T. apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact V].
 - exact H.
Qed.
End lin3e290_scale.

Module lin3e292_room.
Import lin3k_phi lin3e240_wake lin3e136_gap lin3e213_train lin3e214_end lin3e216_room lin3e240_guard lin3e201_budget lin3e126_frz2 lin3e233_middle
 lin3e93_sweep.
Local Open Scope Z_scope.
Definition separation (q p:nat) := (20<=p /\ p+6<=q /\ q+4<=3*p)%nat.
Lemma both_scales q p : separation q p ->
 scales4 q (S p) /\ scales4 (S q) p /\ scales4 (S q) (S p).
Proof. unfold separation,scales4;lia. Qed.
Lemma debit_bound q p : separation q p ->
 Z.of_nat (debit q)<=p4 p.
Proof.
 intros (P & Q). pose proof (cost_upper p P) as B. rewrite <-p4_eq in B.
 eapply Z.le_trans;[|exact B]. apply Nat2Z.inj_le. unfold debit.
 assert (H:(q<=4*p+7)%nat) by lia.
 assert (M:forall x y, (x<=y -> mk2 (2*x+1) x<=mk2 (2*y+1) y)%nat).
 { intros x y U. unfold mk2. repeat first [apply Nat.mul_le_mono |apply Nat.add_le_mono |lia]. }
 specialize (M _ _ H). lia.
Qed.
Lemma ranges q p I : separation q p -> lin3e233_middle.middle q I ->
 Z.of_nat (debit q)<=p4 p /\
 4096*p4 p<=p4 q /\ 100<=p4 p /\
 Z.of_nat (6*Lp p)=8*p4 p-2 /\ Z.of_nat (6*Lp (S p))=32*p4 p-2 /\
 Z.of_nat (wakeCost q)+100<=4*p4 p /\ p4 q<=2*I /\ I<=2*p4 q.
Proof.
 intros A H. destruct (wake_space _ _ (proj1 (both_scales q p A))) as (B & _ & D).
 rewrite fourS in B,D. pose proof (p4_Lp p) as E. rewrite fourS in E.
 pose proof (compare_p4 (S (S (S (S (S (S p)))))) q ltac:(destruct A;lia)) as G.
 rewrite !fourS in G.
 split;[exact (debit_bound _ _ A)|]. unfold lin3e233_middle.middle in H.
 pose proof (scale_square p ltac:(destruct A;lia)). repeat split;try lia;nia.
Qed.
End lin3e292_room.

Module lin3e297_threshold.
Import lin3e9_unit lin3e214_end lin3e239_charge lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast lin3e34_tr lin3e41_tow lin3e261_birth lin3e93_sweep.
Local Open Scope Z_scope.
Lemma costs_positive P : RegSz P -> 0<=KR P /\ 0<=tollL P.
Proof.
 intro R. unfold tollL. rewrite UK_R,KR_R by exact R.
 pose proof (L_A _ R). pose proof (n_A _ R). pose proof (A_big _ R). lia.
Qed.
Lemma merge_floor P M : RegA P -> 0<=M -> 200*p4 (P+P)<=MRof P M.
Proof.
 intros [R [C _]] U. unfold MRof. rewrite (psiE0_R P R C),p4plus,p4_eq.
 pose proof (proj1 (charge_limits _ R)).
 assert (0<=128*4^Z.of_nat P*M) by
    (apply Z.mul_nonneg_nonneg;[pose proof (A_big _ R);lia|exact U]).
 lia.
Qed.
Theorem birth_floor e u :
 RegA (dP e) -> 0<=dM e -> seedRoom e u ->
 200*p4 (dP e+dP e)<u.
Proof.
 intros R H [_ S0]. pose proof (merge_floor _ _ R H).
 pose proof (proj2 (costs_positive _ (proj1 R))). lia.
Qed.
End lin3e297_threshold.

Module lin3e297_saved.
Import lin3e9_unit lin3e230_tight lin3e213_train lin3e214_end lin3e230_cost lin3e227_upper lin3e42_fast lin3e34_tr lin3e288_reserve lin3e297_threshold
 lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Lemma saved_bounds P G a b :
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N G-4096*p4 (P+P)<=thirdGap P (save P G a b)<=Z.of_N G+4*a.
Proof.
 intros R A B U. destruct (cost_child P R) as (_ & I0 & C).
 pose proof (cost_merge _ _ R U) as M.
 destruct (costs_positive P (proj1 R)) as [K T].
 pose proof (merge_floor _ _ R B) as V.
 pose proof (four_pos (P+P)) as Pos.
 rewrite p4plus in V,Pos |- *.
 unfold thirdGap,save,hold,gz. cbv zeta. unfold MRof in M,V.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 lia.
Qed.
End lin3e297_saved.

Module lin3e299_loose.
Import lin3e41_tow lin3e34_tr lin3e261_birth lin3e30_carry lin3e42_fast lin3e214_end lin3e213_train lin3e297_threshold lin3e38_sz lin3e20_zone
 lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition loose P u : lev :=
 ([(6*lin3e0_fastphi.LpF P)%N],Some (Z.to_N (u-tollL P)),None).
Lemma toll_room P : RegSz P -> tollL P+4100<=8*p4 (S P).
Proof.
 intro R. unfold tollL. rewrite UK_R by exact R.
 change (S P) with (1+P)%nat. rewrite p4plus. change (p4 1) with 4.
 rewrite p4_eq. pose proof (L_A _ R). pose proof (A_big _ R). lia.
Qed.
Lemma reject e u :
 RegA (dP e) -> 0<=dM e -> 0<=u -> u<200*p4 (dP e+dP e) ->
 ~InvLd e (seedRow e u).
Proof.
 intros R N U B [_ [_ [_ H]]].
 pose proof (merge_floor _ _ R N).
 pose proof (proj2 (costs_positive _ (proj1 R))).
 change (MRof (dP e) (dM e)+4<=Z.of_N (Z.to_N (u-tollL (dP e)))) in H. lia.
Qed.
Theorem untracked P u :
 RegA P -> 8*p4 (S P)<u<200*p4 (P+P) ->
 4100<=u-tollL P /\
 (forall X,AscV P X u [] (Z.to_N X) [loose P u]) /\
 (forall e,dP e=P -> 0<=dM e -> ~InvLd e (seedRow e u)).
Proof.
 intros R [L U]. pose proof (toll_room _ (proj1 R)).
 pose proof (four_pos (S P)). split;[lia|]. split.
 - intro X. apply ascV_nil;[pose proof (proj1 (proj1 R));lia|unfold tollL in *;lia|lia].
 - intros e E M. subst P. apply reject;assumption || lia.
Qed.
End lin3e299_loose.

Module lin3e306_cross.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e27_inv lin3e34_tr lin3e223_place
 lin3e40_cross lin3e40_lvg lin3e15_ucls lin3e41_tow lin3e20_zone.
Local Open Scope Z_scope.
Definition six_gap P := (6*lin3e0_fastphi.LpF P)%N.
Definition merge_values P r rho m :=
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) true /\
 psi (FE (PEof P) tE) rho=128*4^Z.of_nat P*r+PEc (S P) (KR P) true.
Definition admissible_input d r :=
 Firstd d r [] /\ capS (dlam d) (dkap d) (dM d) r [].
Theorem loose_cross d r s n G :
 let P:=dP d in let L:=six_gap P in let cl:=dcl d in
 LvD d -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 admissible_input d r ->
 exists a b rho m,
 Crosses P s n G [L] [bigToken s n] a b (L-ue cl) /\
 mergeB (S P) a b (L-ue cl) (dtsN P)=Some (PEof P,rho,m) /\
 merge_values P r rho m.
Proof.
 intros P L cl H T E [F Cap]. pose proof H as U.
 destruct H as (HP & _ & (Hok & Hr & He) & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ U [] r L
   (TrGL_nil _ _ _ _ _ _) F Cap J) as (C & _ & _ & _ & _ & M & R & _).
 change (dlo d<=r<=dM d) in R.
 change (r mod 4^Z.of_nat (S (dh d))=dc d) in M.
 assert (Band:0<=dD0 d+4*r<=4^Z.of_nat P) by (unfold P;clear - LO D0 DM R;lia).
 rewrite <- E in C.
 pose proof (mergeU_core cl Hok Hr He P HP (dent d) (dk0 d) (dh d) (dc d)
   (KR P) (dD0 d) eq_refl D W B [] s n G T C) as Q.
 cbv zeta in Q. rewrite E in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & X & Y & Z0 & A & Labels).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Labels.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (@rev Z)) in Labels. rewrite <-map_rev,rev_involutive in Labels.
   destruct Bs as [|d0 [|f tl]];try discriminate.
   injection Labels as V. apply N2Z.inj in V. subst d0. reflexivity. }
 subst Bs. exists a,b,rho,m.
 assert (J0:PEof P=(2*S P+2)%nat) by (unfold PEof;(clear - P;lia)).
 unfold merge_values. rewrite J0. exact (conj X (conj Y (conj Z0 A))).
Qed.
End lin3e306_cross.

Module lin3e306_descend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb lin3e223_place lin3e41_tow
 lin3e230_enter lin3e20_zone lin3e306_cross lin3e227_upper lin3e299_loose.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition loose_down P l rho m h Rt :=
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (PEof P) tE) rho)))
   (tc tE *> [S0]^^(h-4) *> den Rt 0inf).
Definition left_gap P u := Z.to_nat (u-tollL P).
Theorem loose_descend d r s n G u Rt l :
 let P:=dP d in let h:=left_gap P u in
 LvD d -> (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 admissible_input d r -> 4100<=h ->
 exists rho m,
 (rho<LpN (PEof P))%N /\ merge_values P r rho m /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 loose_down P (ls l (btoks [bigToken s n])) rho m h Rt.
Proof.
 intros P h K T E F H.
 destruct (loose_cross d r s n G K T E F) as (a & b & rho & m & (_ & _ & Walk0) & M & A).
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
End lin3e306_descend.

Module lin3e306_gap.
Import lin3e34_tr lin3e41_tow lin3e213_train lin3e216_room lin3e212_merge lin3e212_cost lin3e214_ceiling lin3e20_zone lin3e306_cross lin3e227_upper
 lin3e306_descend lin3e214_end lin3e42_fast lin3e27_geo lin3e288_class lin3e292_room lin3e297_threshold lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma input_range d r : LvD d -> admissible_input d r ->
 0<=r /\ 4*r<=4^Z.of_nat (dP d).
Proof.
 intros D [[_ [B _]] C]. unfold capS in C.
 cbn [length] in C. change (Z.of_nat 0) with 0 in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 pose proof (vL_mono _ (proj1 (proj2 D)) _ _ _ C) as H.
 pose proof (max_width d D). pose proof (proj1 (proj2 (proj2 (proj2 D)))). lia.
Qed.
Definition short_gap P u :=
 4100<=u-tollL P /\ 2*(u-tollL P)<=p4 (PEof P).
Lemma exact_gap P u : short_gap P u ->
 (4100<=left_gap P u)%nat /\ 2*Z.of_nat (left_gap P u)<=p4 (PEof P).
Proof. unfold short_gap,left_gap;lia. Qed.
Local Opaque tollL.
Theorem saved_gap P span u :
 RegA P -> separation (S P) span ->
 4100<=u-tollL P -> 2*u<=16386*p4 (span+S P) ->
 short_gap P u.
Proof.
 intros R [_ [B _]] L T.
 pose proof (compare_p4 (8+(span+S P)) (PEof P) ltac:(unfold PEof;lia)) as W.
 rewrite p4plus in W. change (p4 8) with 65536 in W.
 pose proof (four_pos (span+S P)).
 pose proof (proj2 (costs_positive _ (proj1 R))). split;lia.
Qed.
Definition deficit P r h := lin3e212_merge.debit P r-Z.of_nat (h-4).
Lemma deficit_band d r h : RegA (dP d) -> LvD d -> admissible_input d r ->
 2*Z.of_nat h<=p4 (PEof (dP d)) ->
 let P:=dP d in let q:=PEof P in
 p4 q<=2*deficit P r h /\ 2*deficit P r h<3*p4 q.
Proof.
 intros S0 H R W P q. destruct (input_range _ _ H R) as [A B].
 pose proof (lin3e212_cost.merge_floor P S0 r A).
 pose proof (lin3e214_ceiling.ceiling P S0 r ltac:(pose proof (proj1 (proj1 S0));unfold P;lia) B).
 unfold deficit,lin3e212_merge.debit,q,P in *. rewrite p4_eq in W |- *. lia.
Qed.
End lin3e306_gap.

Module lin3e306_contact.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3r13_psi lin3r19_jump lin3e9_unit lin3e9_inv lin3e27_merge lin3e223_place lin3e41_tow
 lin3e213_train lin3e230_enter lin3e190_merge lin3e212_merge lin3e213_contact lin3e220_boundary lin3e20_zone lin3e306_cross lin3e299_loose
 lin3e306_descend lin3e42_fast lin3e306_gap lin3e93_sweep.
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
Theorem loose_contact d r s n G u Rt l :
 let P:=dP d in
 RegA P -> LvD d -> admissible_input d r -> short_gap P u ->
 (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 contact_info P r u /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 contact_at P r u (ls l (btoks [bigToken s n])) (den Rt 0inf).
Proof.
 intros P R H F B L E. destruct (exact_gap P u B) as [A W].
 destruct (loose_descend d r s n G u Rt l H L E F A) as (rho & m & X & M & Path).
 set (h:=left_gap P u) in *. set (q:=PEof P) in *.
 pose proof (deficit_band d r h R H F W) as T. cbv zeta in T. fold P q in T.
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
End lin3e306_contact.

Module lin3e306_arrival.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e223_place lin3e41_tow lin3e230_enter lin3e20_zone lin3e306_cross
 lin3e299_loose lin3e42_fast lin3e306_gap lin3e306_contact.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition encounter P u :=
 forall d r s n G Rt l, dP d=P -> LvD d -> admissible_input d r ->
 (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 contact_info P r u /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 contact_at P r u (ls l (btoks [bigToken s n])) (den Rt 0inf).
Lemma on_arrival P u :
 RegA P -> short_gap P u -> encounter P u.
Proof.
 intros R H d r s n G Rt l E K B L T. subst P.
 exact (loose_contact d r s n G u Rt l R K B H L T).
Qed.
End lin3e306_arrival.

Module lin3e514_deficit.
Import lin3e20_zone lin3e223_place lin3e366_join lin3e371_drain lin3e476_step lin3e230_fire lin3e371_end lin3e224_cross lin3e233_train lin3e366_train
 lin3e209_supply lin3e373_return lin3e359_end lin3e35_kap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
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
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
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
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e223_place.upperP.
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

Module lin3e564_request.
Import lin3e476_step lin3e521_scale lin3e514_deficit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e227_upper.tollL.
Definition riseHeight k := dvHeight (upstairs k) (jump_at k).
End lin3e564_request.

Module lin3e539_limit.
Import lin3e20_zone lin3e38_sz lin3e39_sz lin3e42_fast lin3e306_gap lin3e306_contact lin3e372_price lin3e371_end lin3e214_ceiling lin3e212_merge
 lin3e216_room lin3e521_scale lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi.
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

Module lin3e537_cross.
Import lin3b1_jump lin3e9_unit lin3e17_val lin3e17_valb lin3e20_asc lin3e34_tr lin3e223_place lin3e15_ucls lin3e41_tow lin3e20_zone lin3e306_cross
 lin3e288_class lin3e503_direct lin3e525_core lin3e525_pass lin3e525_tick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition loneAdmission d r := budgeted d r [] /\ merge_test (dP d) (dD0 d) r.
Lemma lone_range d r : loneAdmission d r ->
 dlo d<=r<=dM d /\ 0<=r /\ 4*r<=4^Z.of_nat (dP d).
Proof.
 intros [[K [_ [_ B]]] _].
 change (newL (dP d) r []) with [r] in B. inversion B as [|? ? [R _] _].
 pose proof (max_width d K). pose proof (proj1 (proj2 (proj2 (proj2 K)))). lia.
Qed.
Theorem lone_cross d r s n G :
 let P:=dP d in let L:=six_gap P in let cl:=dcl d in
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 loneAdmission d r ->
 exists a b rho m,
 Crosses P s n G [L] [bigToken s n] a b (L-ue cl) /\
 mergeB (S P) a b (L-ue cl) (dtsN P)=Some (PEof P,rho,m) /\
 merge_values P r rho m.
Proof.
 intros P L cl T E I.
 pose proof (proj1 (lone_range _ _ I)) as R.
 destruct I as [[H [HP F]] M].
 destruct H as (_ & _ & Cl & LO & _ & Gap & D & _ & B & D0 & DM & _ & _ & _ & J).
 pose proof (proj1 (tested_cross cl P _ _ r [] L HP LO Gap F J)) as C.
 assert (Band:0<=dD0 d+4*r<=4^Z.of_nat P) by (unfold P;clear - LO D0 DM R;lia).
 rewrite <- E in C.
 pose proof (pattern_merge cl Cl P HP (KR P) (dD0 d) eq_refl D B [] s n G T C) as Q.
 cbv zeta in Q. rewrite E in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & X & Y & Z0 & A & Labels).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Labels.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (@rev Z)) in Labels. rewrite <-map_rev,rev_involutive in Labels.
   destruct Bs as [|d0 [|f tl]];try discriminate.
   injection Labels as V. apply N2Z.inj in V. subst d0. reflexivity. }
 subst Bs. exists a,b,rho,m.
 assert (J0:PEof P=(2*S P+2)%nat) by (unfold PEof;lia).
 unfold merge_values. rewrite J0. exact (conj X (conj Y (conj Z0 A))).
Qed.
End lin3e537_cross.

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

Module lin3i25_sizes.
Import lin3e20_zone lin3e35_kap lin3e201_apply lin3e217_train lin3e218_return lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path lin3e226_train
 lin3e226_space lin3e233_train lin3e233_mark lin3e240_guard lin3e242_limit lin3e521_scale.
Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales4 := lin3e240_guard.scales4.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Fixpoint rowP (C J:nat) : nat := match J with 0 => C | S i => Pnx (rowP C i) end.
Definition exitOf (C J E:nat) : nat := 3+z3 (S (rowP C J)) (E-2).
Definition touchOf (C J E:nat) : nat := finalSize (PEof (rowP C J)) (E-1).
Fixpoint farE (e C J:nat) : nat :=
 match J with 0 => e | S i => touchOf C i (exitOf C i (farE e C i)) end.
Definition farX (e C J:nat) : nat := exitOf C J (farE e C J).
Lemma rowP_closed C J : 3*rowP C J+8=4^J*(3*C+8).
Proof.
 induction J as [|J IH];[simpl;lia|].
 change (rowP C (S J)) with (Pnx (rowP C J)). rewrite Nat.pow_succ_r'. unfold Pnx. lia.
Qed.
Lemma farE_low e C J : e<=farE e C J.
Proof.
 induction J as [|J IH];[apply le_n|].
 change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 unfold touchOf,exitOf,finalSize,z3,PEof. lia.
Qed.
Lemma farE_step e C J : 2<=e -> farE e C (S J)=farE e C J+3*rowP C J+9.
Proof.
 intro H. pose proof (farE_low e C J).
 change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 unfold touchOf,exitOf,finalSize,z3,PEof. lia.
Qed.
Lemma farX_step e C J : 2<=e -> farX e C J=farE e C J+rowP C J+4.
Proof.
 intro H. pose proof (farE_low e C J). unfold farX,exitOf,z3. lia.
Qed.
Theorem farE_closed e C J : 2<=e -> 3*farE e C J+(3*C+8)=3*e+4^J*(3*C+8)+3*J.
Proof.
 intro H. induction J as [|J IH];[simpl;lia|].
 rewrite (farE_step e C J H). pose proof (rowP_closed C J). rewrite Nat.pow_succ_r'. lia.
Qed.
Theorem farX_closed e C J : 2<=e -> 3*farX e C J+(3*C+8)+4=3*e+2*(4^J*(3*C+8))+3*J+8.
Proof.
 intro H. rewrite (farX_step e C J H).
 pose proof (farE_closed e C J H). pose proof (rowP_closed C J). lia.
Qed.
Lemma far_under e C J : 2<=e -> e+J+4<=C -> farE e C J+4<=rowP C J.
Proof.
 intros H G. pose proof (farE_closed e C J H). pose proof (rowP_closed C J). lia.
Qed.
Theorem life_spacing e C J : 10<=e -> e+J+4<=C -> spacing (rowP C J) (farX e C J-1).
Proof.
 intros H G. pose proof (far_under e C J ltac:(lia) G). pose proof (farE_low e C J).
 rewrite (farX_step e C J ltac:(lia)). unfold spacing,PEof. lia.
Qed.
Theorem touch_scales e C J : 10<=e -> e+J+4<=C -> scales4 (PEof (rowP C J)) (farX e C J-1).
Proof.
 intros H G. pose proof (far_under e C J ltac:(lia) G). pose proof (farE_low e C J).
 rewrite (farX_step e C J ltac:(lia)). unfold scales4,PEof. lia.
Qed.
Theorem exit_scales e C J : 10<=e -> e+J+5<=C ->
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof.
 intros H G. pose proof (far_under e C (S J) ltac:(lia) ltac:(lia)). pose proof (farE_low e C (S J)).
 pose proof (farE_step e C J ltac:(lia)). pose proof (farE_low e C J).
 change (rowP C (S J)) with (Pnx (rowP C J)) in *. unfold scales3,Pnx in *. lia.
Qed.
Lemma farE_mono e C J : 2<=e -> farE e C J<=farX e C J /\ farX e C J<=farE e C (S J).
Proof.
 intro H. rewrite (farX_step e C J H),(farE_step e C J H). lia.
Qed.
Theorem exit_gap n :
 4*exitSize n+22*P0K (level n)+38=4*Pnx (upperP (level n)).
Proof.
 destruct (lin3e217_train.older_sizes n) as (_ & D & _).
 destruct (lin3e201_apply.sizes n) as (_ & W & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit,lin3e225_path.childP,lin3e224_cross.qHigh,
   lin3e221_loop.level,lin3e223_place.upperP,Pnx,lin3e218_return.depth,PK,lin3e197_dash.wide in *.
 cbv zeta in D. lia.
Qed.
Theorem growth_room n J : J+5<=5*P0K (level n) ->
 exitSize n+J+5<=Pnx (upperP (level n)).
Proof. intro H. pose proof (exit_gap n). lia. Qed.
Theorem level_life n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 10<=e -> J+5<=5*P0K (level n) ->
 spacing (rowP C J) (farX e C J-1) /\ scales4 (PEof (rowP C J)) (farX e C J-1) /\
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof.
 intros e C H G. pose proof (growth_room n J G) as R. fold e C in R.
 split;[exact (life_spacing e C J H ltac:(lia))|].
 split;[exact (touch_scales e C J H ltac:(lia))|exact (exit_scales e C J H R)].
Qed.
Lemma exit_ten n : 10<=exitSize n.
Proof.
 destruct (lin3e226_space.exit_scale n) as (A & _ & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit. lia.
Qed.
Theorem level_rows n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 J+5<=5*P0K (level n) ->
 spacing (rowP C J) (farX e C J-1) /\ scales4 (PEof (rowP C J)) (farX e C J-1) /\
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof. intros e C G. exact (level_life n J (exit_ten n) G). Qed.
Theorem level_far n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 3*farE e C J+(3*C+8)=3*e+4^J*(3*C+8)+3*J /\
 3*farX e C J+(3*C+8)+4=3*e+2*(4^J*(3*C+8))+3*J+8.
Proof.
 intros e C. pose proof (exit_ten n).
 split;[apply farE_closed|apply farX_closed];fold e;lia.
Qed.
End lin3i25_sizes.
