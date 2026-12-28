(* 26 former files, each a module of its old name. *)
From L3 Require lin3e775_mark.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e108_to_xv8_fall
 e110_to_e766_turn e126_to_e402_gate e12_to_e12_place e15_to_e17_bval e17_to_e54_endl e210_to_e690_price e221_to_e308_gate e22_aend_to_aend
 e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e448_to_e450_trail e485_to_e493_digits e516_to_e581_gate e556_to_i44_tape
 e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e89_to_e701_range e98_frz0_to_wake e98_to_e106_ev e9_to_e16_pi r2_to_r6_sym r_to_t_count
 v07_to_xw2_touch.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e702_cancel.
Import lin3t_round lin3b1_jump lin3e9_unit lin3r20_jumpc lin3e17_bval lin3e27_merge lin3e22_climb lin3e702_origin.
Local Open Scope Z_scope.
Lemma jump_credit p : (1<=p)%nat ->
 2048*4^Z.of_nat (2*S p-3)=32*(4^Z.of_nat p*4^Z.of_nat (S (S p))).
Proof.
 intro H. rewrite <-Z.pow_add_r by lia.
 replace (Z.of_nat p+Z.of_nat (S (S p))) with (3+Z.of_nat (2*S p-3)) by lia.
 rewrite Z.pow_add_r by lia. change (4^3) with 64. ring.
Qed.
Theorem same_PE p K : (1<=p)%nat -> PEc (S p) K false = PEc (S p) K true.
Proof.
 intro H. unfold PEc. rewrite origin_shift. replace (S p-1)%nat with p by lia.
 change (Z.of_nat (hdd false)) with 1. change (Z.of_nat (hdd true)) with 0.
 rewrite jump_credit by exact H. ring.
Qed.
Lemma off_cost p :
 3*Z.of_N (offR (FO (S p) t1) (regN true)) -
 3*Z.of_N (offR (FO (S p) t1) (regN false)) + 1 = 4^Z.of_nat (S (S p)).
Proof.
 pose proof (six_LpN (S p)) as E.
 change (3*Z.of_N (LpN (S p)+1) - 3*1 + 1 = 4^Z.of_nat (S (S p))). lia.
Qed.
Theorem same_OG p K : (1<=p)%nat -> OGc (S p) K false = OGc (S p) K true.
Proof.
 intro H. unfold OGc, CB. rewrite origin_shift. replace (S p-1)%nat with p by lia.
 change (Z.of_nat (hdd false)) with 1. change (Z.of_nat (hdd true)) with 0.
 rewrite jump_credit by exact H. pose proof (off_cost p) as E. replace (4^Z.of_nat (S (S p))) with (3*Z.of_N (offR (FO (S p) t1) (regN true)) - 3*Z.of_N (offR (FO (S p) t1) (regN false)) + 1) by exact E. ring.
Qed.
End lin3e702_cancel.

Module lin3e767_merge.
Import Individual62 lin3b1_jump lin3e9_unit lin3e20_zone lin3e38_sz lin3t_round lin3r13_psi lin3e27_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition costData P x rho m :=
 (3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true) /\
 (psi (FE (PEof P) tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true).
End lin3e767_merge.

Module lin3e772_merge.
(* The merge theorems ask of a price x only that some window accepts its offset, on both banks; the first digit, the place and the residue of the window do not matter. *)
Import List Arith Lia NArith ZArith Individual62 ES_v3 lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick
 lin3e17_val lin3e17_valb lin3e28_merge lin3e32_val lin3e702_origin lin3e702_cancel lin3e767_cross lin3e767_merge lin3e772_res lin3e772_index lin3e772_bounds
 ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition fits P x := exists ent k h,forall hb,
 mwin ent P k h (Z.to_N ((offset P hb (KR P) x) mod 4^Z.of_nat (S (S h))))=true.
Lemma window_size ent P k h w : mwin ent P k h w=true -> (h<=P)%nat.
Proof.
 unfold mwin. cbv zeta. intro W.
 repeat match goal with H:(_ && _)%bool=true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
 repeat match goal with H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H end. lia.
Qed.
Lemma window_fits ent P k h c x :
 mwin ent P k h (Z.to_N ((offset P true (KR P) c) mod 4^Z.of_nat (S (S h))))=true -> x mod mZ h=c -> fits P x.
Proof.
 intros W Mod. pose proof (window_size _ _ _ _ _ W) as U. exists ent,k,h. intro hb.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B. rewrite Mod in B.
 replace (offset P hb (KR P) x)
 with (offset P true (KR P) c+(x/mZ h-(if hb then 0 else 4^Z.of_nat (P-h)))*4^Z.of_nat (S (S h)));[rewrite Z.mod_add by (apply Z.pow_nonzero;lia);exact W|].
 assert (Q:4^Z.of_nat (S (S P))=4^Z.of_nat (P-h)*(4*mZ h)).
 { unfold mZ. rewrite <-Z.pow_succ_r,<-Z.pow_add_r by (clear;lia). f_equal. clear - U;lia. }
 rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia. fold (mZ h). unfold offset. rewrite B at 2. destruct hb;[|rewrite origin_shift,Q];ring.
Qed.
Lemma level_fits d x : LvD d -> x mod mZ (dh d)=dc d -> fits (dP d) x.
Proof. intros (_ & _ & _ & _ & _ & _ & E & W & _). rewrite E in W. exact (window_fits _ _ _ _ _ _ W). Qed.
Lemma level_small d : LvD d -> (ue (dcl d)<=100)%N.
Proof. intro D. exact (proj2 (proj2 (proj1 (proj2 (proj2 D))))). Qed.
Lemma index_from_contact P e x a b :
 RegSz P -> (e<=100)%N -> contactData P x (sixGap P-e)%N a b -> Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e.
Proof.
 intros Sz Small (_ & _ & B & _). pose proof (ample P Sz) as H. unfold sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *. lia.
Qed.
Theorem merge_at P x a b G :
 let hb:=(LpN (S P) <? a)%N in RegSz P -> fits P x -> contactData P x G a b ->
 (1<=(if hb then a-LpN (S P)-1 else a-1)<LpN (S P))%N ->
 4-8*4^Z.of_nat P<budgetAt P hb x -> 15*budgetAt P hb x<=112*4^Z.of_nat P ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros hb Sz (ent & k & h & W) (Ha & Hg & B & U) R M Floor.
 pose proof (hit_offset P a G (KR P) x R Hg B) as E. rewrite <-(bank_offset P hb x Sz) in M,Floor.
 destruct (signed_win ent P k h a b G _ R Hg E M Floor (W hb)) as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by (clear;lia).
 pose proof (mergeG_bOf (S P) a b G q rho m (KR P) x) as V. rewrite E0 in V. destruct (V EM B U) as (Eq & OG & PE).
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;(clear;lia)). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE. pose proof (proj1 Sz) as P1.
 destruct hb;[|rewrite same_OG in OG by (clear - P1;lia);rewrite same_PE in PE by (clear - P1;lia)];exact (conj OG PE).
Qed.
Theorem inside_fits P e x a b :
 RegSz P -> (e<=100)%N -> fits P x -> contactData P x (sixGap P-e)%N a b -> 0<=x -> mergeRange P e x ->
 exists rho m,mergeB (S P) a b (sixGap P-e)%N (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros Sz Small F C Pos Range.
 destruct (in_range P a x e Sz Small (proj1 C) (index_from_contact _ _ _ _ _ Sz Small C) Pos Range) as (R & L & Floor).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). apply merge_at;try assumption. lia.
Qed.
End lin3e772_merge.

Module lin3e773_drop.
Import Individual62 lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_asc lin3e38_sz lin3e525_tick lin3t_round lin3e767_cross lin3e772_index
 lin3e35_hcr lin3e16_turn lin3r19_jump lin3e212_edge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition usedTo P a j := usedFN (FO (S P) t1) a (a-j).
Lemma move_contact P a b G x j :
 contactData P x G a b -> (j<=a)%N -> (usedTo P a j+6<=G)%N ->
 contactData P x (G-usedTo P a j)%N j (3*(a-j)+b)%N.
Proof.
 intros (Ha & Hg & B & U) J H.
 pose proof (bOf_psi _ _ Ha) as Ba.
 pose proof (bOf_psi (S P) j ltac:(lia)) as Bj.
 pose proof (used_psi (FO (S P) t1) a (a-j) (or_intror eq_refl) Ha ltac:(lia)) as W.
 replace (a-(a-j))%N with j in W by lia. rewrite !psi_t1 in W.
 unfold usedTo in *. split;[lia|]. split;[lia|]. split;lia.
Qed.
Lemma move_cross P s n Y gs Bs a b G j :
 Crosses P s n Y gs Bs a b G -> (j<=a)%N -> (usedTo P a j<=G)%N ->
 Crosses P s n Y gs Bs j (3*(a-j)+b)%N (G-usedTo P a j)%N.
Proof.
 intros (Bt & Ha & Run) J H. split;[exact Bt|]. split;[lia|].
 intros l rr. eapply evstep_trans;[exact (Run l rr)|].
 destruct (phi_jump_N (FO (S P) t1) a (a-j) G (ls l (btoks Bs)) (N.to_nat b) rr
   (or_intror eq_refl) Ha ltac:(lia) H) as (t & _ & R).
 destruct (phiFN_O (S P) a) as [A B]. destruct (phiFN_O (S P) j) as [C D].
 replace (a-(a-j))%N with j in R by lia.
 replace (N.to_nat (3*(a-j)+b)) with (3*N.to_nat (a-j)+N.to_nat b)%nat by lia.
 rewrite A,B,C,D in R. apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma drop_room P a x e :
 let L:=LpN (S P) in let X:=4^Z.of_nat P in
 RegSz P -> (L<a<=2*L)%N ->
 Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e ->
 8*X+3*Z.of_nat P+12<=chargeAt P x ->
 (usedTo P a L+6<=sixGap P-e)%N.
Proof.
 intros L X R [J Ha] B H.
 pose proof (between _ _ _ _ R Ha B) as D. fold L in D.
 pose proof (used_psi (FO (S P) tE) (L+1) 1 (or_introl eq_refl)
   ltac:(change (L+1<=2*L)%N;lia) ltac:(lia)) as I.
 pose proof (single_limit (FO (S P) tE) (L+1) (or_introl eq_refl)
   ltac:(change (1<=L+1<=2*L)%N;lia)) as S0.
 pose proof (used_psi (FO (S P) t1) a (a-L) (or_intror eq_refl) Ha ltac:(lia)) as W.
 replace (L+1-1)%N with L in I by lia. replace (a-(a-L))%N with L in W by lia.
 rewrite !psi_t1 in W. unfold edgeAt in D. fold X in D.
 unfold sixGap,usedTo. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (pow4_L P) as F. rewrite Nat2Z.inj_succ,Z.pow_succ_r in F by lia. fold X in F.
 lia.
Qed.
End lin3e773_drop.

Module lin3e773_lower.
Import Individual62 lin3b1_jump lin3s7_blk lin3e9_inv lin3e15_ucls lin3e20_asc lin3e20_zone lin3e35_kap lin3e38_sz lin3e41_tow lin3e525_tick lin3e17_val
 lin3e17_valb lin3e767_cross lin3e767_merge lin3e772_index lin3e772_bounds lin3e772_merge lin3e773_drop.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition retryBand P x :=
 let A:=chargeAt P x in let X:=4^Z.of_nat P in
 15*A<=112*X \/ (8*X+3*Z.of_nat P+12<=A /\ 15*A<=352*X).
Definition retryPrice d x := 0<=x /\ retryBand (dP d) x.
Lemma lower_fits P x a b G :
 let X:=4^Z.of_nat P in RegSz P -> fits P x -> contactData P x G a b -> (2<=a<=LpN (S P))%N ->
 8*X+4<chargeAt P x -> 15*chargeAt P x<=352*X ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros X Sz F C J Min Max. assert (Low:(LpN (S P) <? a)%N=false) by (apply N.ltb_ge;exact (proj2 J)).
 apply merge_at;try assumption;rewrite Low;[clear - J;lia|unfold budgetAt;fold X;lia..].
Qed.
(* above the first position of the lower bank the head goes back to that position, then merges *)
Theorem retry_fits P e x s n Y gs Bs a b :
 let G:=(sixGap P-e)%N in RegSz P -> (e<=100)%N -> fits P x -> 0<=x -> retryBand P x ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v,
   Crosses P s n Y gs Bs j m H /\
   mergeB (S P) j m H (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros G Sz Small F Pos Price Run C. pose proof (index_from_contact _ _ _ _ _ Sz Small C) as B. pose proof (proj1 C) as Ha.
 destruct Price as [High|[Large Max]].
 { exists a,b,G. destruct (inside_fits P e x a b Sz Small F C Pos (or_introl High)) as (i & v & M). exists i,v. exact (conj Run M). }
 assert (Min:8*4^Z.of_nat P+4<chargeAt P x) by (clear - Large;lia).
 destruct (N.le_gt_cases a (LpN (S P))) as [J|J].
 - exists a,b,G. destruct (lower_fits P x a b G Sz F C (conj (low_two P a x e Sz Small Ha B Max) J) Min Max) as (i & v & M). exists i,v. exact (conj Run M).
 - pose proof (drop_room P a x e Sz (conj J Ha) B Large) as H. fold G in H. apply N.lt_le_incl in J.
   assert (I:(2<=LpN (S P)<=LpN (S P))%N) by (rewrite LpN_S;pose proof (LpN_pos P);lia).
   destruct (lower_fits P x _ _ _ Sz F (move_contact _ _ _ _ _ _ C J H) I Min Max) as (i & v & M).
   do 3 eexists. exists i,v. split;[|exact M]. exact (move_cross _ _ _ _ _ _ _ _ _ _ Run J (N.le_trans _ _ _ (N.le_add_r _ _) H)).
Qed.
Theorem retry_merge d x s n Y gs Bs a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> retryPrice d x -> x mod mZ (dh d)=dc d ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v,
   Crosses P s n Y gs Bs j m H /\
   mergeB (S P) j m H (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof. intros P e G D Sz [Pos Price] Mod. exact (retry_fits P e x s n Y gs Bs a b Sz (level_small d D) (level_fits d x D Mod) Pos Price). Qed.
End lin3e773_lower.

Module lin3e774_cost.
Import lin3t_round lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_law
 lin3e17_bval lin3e22_aend lin3e27_merge lin3e774_residue lin3e35_hcr lin3e20_zone lin3e767_cross lin3e767_merge lin3e702_origin lin3e702_cancel.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition paidEnd p x W b :=
 let E:=KR p-4*x+Cw (S p) false in
 Ev W=4^Z.of_nat p*E-cK p /\
 Z.of_N b+Z.of_N (cellsW W)=KR p-3*x-3-E-2*Z.of_nat (S p)+Z.of_N (qK p).
Lemma count_end p a b G x w W v :
 (1<=p)%nat -> contactData p x G a b ->
 okG w -> length w=S p -> (idx w+LpN (S p)+1=a)%N ->
 Ev w=Z.of_N (bOf (S p) a)+Cw (S p) true ->
 Ev W=absT (Ev w+scale (S (S p))) G (dtsN p) ->
 (v+cellsW W+1=b+cellsW w+absQ G (dtsN p))%N ->
 paidEnd p x W v.
Proof.
 intros P (A & H & D & B) K L I Val End Q.
 pose proof (idx3 w (okG_fex _ K)) as J. rewrite L in J.
 pose proof (pow4_L (S p)) as F. fold (scale (S (S p))) in F.
 pose proof (origin_shift p) as O. fold (scale (S (S p))) in O.
 assert (E:Ev w+scale (S (S p))-Z.of_N (G-2)+6*Z.of_N (LpN p)-6=
           KR p-4*x+Cw (S p) false) by lia.
 rewrite absT_G,E in End by exact P.
 unfold paidEnd. split;[exact End|].
 rewrite absQ_G in Q by exact P.
 assert (R:(qK p=6*LpN p+qK (p-1))%N).
 { destruct p;[lia|]. cbn [qK]. replace (S p-1)%nat with p by lia. reflexivity. }
 lia.
Qed.
Lemma cost_end p x u b :
 (1<=p)%nat -> NF u -> length u=(2*p-2)%nat -> okG (wEof false u) ->
 paidEnd p x (u++[pB;pDp;pB]) b ->
 costData p x (idx (wEof false u)) (b+9)%N.
Proof.
 intros P N L K [V C].
 pose proof (Ev_wE false u N) as A. rewrite V in A.
 replace (S (length u)) with (2*S p-3)%nat in A by lia.
 pose proof (cells_wE false u N) as D.
 pose proof (idx3 _ (okG_fex _ K)) as E.
 assert (J:length (wEof false u)=PEof p) by (rewrite wE_length;unfold PEof;lia).
 rewrite J in E. pose proof (psiE_Ev _ _ K J) as F.
 unfold costData. rewrite <-same_PE,<-same_OG by lia.
 unfold PEc,OGc,CB. replace (S p-1)%nat with p by lia.
 change (offR (FO (S p) t1) (regN false)) with 1%N.
 replace (2*S p+2)%nat with (PEof p) by (unfold PEof;lia).
 unfold PEof in *. clear -A C D E F P. split;nia.
Qed.
End lin3e774_cost.

Module lin3e774_merge.
Import lin3r_rules lin3t_round lin3b1_jump lin3d28_dd lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_word lin3e17_ddj lin3e22_climb lin3e22_aend
 lin3e27_merge lin3e774_tail lin3e20_zone lin3e767_cross lin3e767_merge lin3e774_cost.
Local Open Scope N_scope. Local Open Scope Z_scope.
Theorem finish_train p h a b G x w :
 (2<=h)%nat -> (3*h<=p)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 contactData p x G a b -> okG w -> length w=S p -> (1<=idx w)%N ->
 (idx w+LpN (S p)+1=a)%N -> Ev w=Z.of_N (bOf (S p) a)+Cw (S p) true ->
 through h (S p) p w G ->
 exists i m,merges p a b G i m /\ costData p x i m.
Proof.
 intros H P Size Data K L I A E (u & W & N & Form & Ok & Len & Id & Val & Run).
 destruct (Run 0inf (N.to_nat b) 0inf) as (v & C & _). rewrite N2Nat.id in C.
 pose proof (count_end p a b G x w W (N.of_nat v) ltac:(lia) Data K L A E Val C) as End.
 assert (Big:(62<=N.of_nat v)%N).
 { pose proof (cellsW_le3 W) as R. rewrite Len in R. rewrite absQ_G in C by lia.
   pose proof (qK_ge (p-1)) as F. pose proof (p4_le h (p-1)%nat ltac:(lia)) as B.
   clear -R F B C Size H P. lia. }
 subst W.
 destruct (tail_run p h false u v 4100 0inf 0inf H Size N Len Big ltac:(clear;lia))
   as (Nu & Lu & Ku & _).
 set (Zf:=wEof false (u++repCA (h-1))).
 exists (idx Zf),(N.of_nat v+9)%N.
 split;[|exact (cost_end p x _ _ ltac:(lia) Nu Lu Ku End)].
 split.
 - pose proof (proj1 (proj2 (okG_blk _ Ku))) as R.
   rewrite wE_length in R. unfold PEof. replace (2*p+4)%nat with (length (u++repCA (h-1))+6)%nat by lia. exact R.
 - intros g l rr Hg. destruct (Run l (N.to_nat b) (Dd *> [S0]^^(N.to_nat g) *> rr)) as (j & Price & Path).
   assert (J:j=v) by (clear -Price C;lia). subst j.
   destruct (reg_phi _ true _ K L I) as [R _].
   assert (D:stOf (S p) true (idx w)=a).
   { unfold stOf,offR. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
   rewrite D,(proj1 (phiFN_O _ _)) in R. rewrite R.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (tail_run p h false u v g l rr H Size N Len Big Hg)))).
Qed.
End lin3e774_merge.

Module lin3e774_inside.
Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_psi lin3e20_asc lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_sz lin3e41_tow
 lin3e525_tick lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land lin3e35_hcr lin3e767_cross lin3e767_merge lin3e774_path
 lin3e772_index lin3e772_merge lin3e773_lower lin3e774_merge.
Local Open Scope Z_scope.
Local Opaque AP.
Definition trainPrice d x :=
 let P:=dP d in
 0<=x /\ 15*chargeAt P x<=352*scale P /\
 (middle P x -> good P (dh d) (startT P x)).
Lemma train_limits d x :
 RegSz (dP d) -> trainPrice d x ->
 x<=AP (dP d) /\ chargeAt (dP d) x<=24*4^Z.of_nat (dP d).
Proof.
 intros R (_ & M & _).
 rewrite AP_R by exact R. pose proof (pow4_L (dP d)) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (proj1 R). pose proof (LpN_lin (dP d)). unfold scale,chargeAt in *. lia.
Qed.
Lemma middle_walk P h e x a b :
 let G:=(sixGap P-e)%N in RegSz P -> (e<=100)%N -> middle P x -> goodL P h (startT P x) -> contactData P x G a b ->
 exists i m,merges P a b G i m /\ costData P x i m.
Proof.
 intros G R Small [Lo Hi] Good C. pose proof (index_from_contact _ _ _ _ _ R Small C) as J. pose proof C as (Ha & Hg & _ & _).
 assert (H:(LpN (S P)+1<a)%N).
 { destruct (N.le_gt_cases a (LpN (S P)+1)) as [A|A];[|exact A].
   pose proof (proj1 (bank_comparison _ _ _ _ R Ha J) A) as F. unfold edgeAt in F.
   pose proof (pow4_L P) as Q. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia.
   pose proof (LpN_lin P). pose proof (proj1 R). unfold scale in Hi. lia. }
 set (r:=(a-LpN (S P)-1)%N).
 assert (I:(1<=r<LpN (S P))%N) by (unfold r;(clear - H Ha;lia)).
 set (w:=blkN (S P) r).
 assert (K:okG w) by (apply blk_okG;exact (proj2 I)).
 assert (L:length w=S P) by apply blkN_length.
 assert (X:idx w=r) by (apply idx_blkN;exact (proj2 I)).
 assert (Y:Ev w=Z.of_N (bOf (S P) a)+Cw (S P) true).
 { assert (T:(LpN (S P) <? a)%N=true) by (apply N.ltb_lt;lia).
   pose proof (entry_Ev (S P) a (Z.of_N (bOf (S P) a)) 0) as F.
   rewrite T in F. specialize (F (proj1 I) (proj2 I) ltac:(lia)). unfold w,r. clear - F;lia. }
 assert (Z:aim w G=startT P x).
 { unfold aim,startT,scale. pose proof (D0_R P R) as Q.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia. unfold chargeAt. pose proof (LpN_pos P). pose proof (ample P R) as Am.
   unfold G,sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *. clear - Am Small J Q Y;lia. }
 destruct (proj1 (proj2 (proj2 Good))) as (Hh & Size & Sz & _). rewrite <-X in I.
 refine (finish_train P h a b G x w Hh Size Sz C K L (proj1 I) ltac:(rewrite X;unfold r;(clear - H;lia)) Y _).
 assert (T:clock P (startT P x) 0 P (aim w G)) by (rewrite Z;apply first_clock;unfold startT;lia).
 exact (run_clock P _ _ Good P 0 (S P) w G T ltac:(clear;lia) ltac:(clear - Hh Size;lia) K L (proj1 I) Hg
    ltac:(rewrite Z;pose proof (proj1 (proj2 Good)) as V;pose proof (scale_pos (S P)) as V1;(clear - V V1;lia))).
Qed.
Lemma middle_merge d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> middle P x -> good P (dh d) (startT P x) ->
 contactData P x G a b ->
 exists i m,merges P a b G i m /\ costData P x i m.
Proof. intros P e G D R M Good. exact (middle_walk P _ e x a b R (level_small d D) M (good_L _ _ _ Good)). Qed.
Theorem train_fits P h e x s n Y gs Bs a b :
 let G:=(sixGap P-e)%N in RegSz P -> (e<=100)%N -> fits P x ->
 0<=x -> 15*chargeAt P x<=352*scale P -> (middle P x -> goodL P h (startT P x)) ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v, Crosses P s n Y gs Bs j m H /\
   merges P j m H rho v /\ costData P x rho v.
Proof.
 intros G R Small F Pos Max Good Run C.
 assert (Raw:retryBand P x -> exists j m H rho v, Crosses P s n Y gs Bs j m H /\ merges P j m H rho v /\ costData P x rho v).
 { intro B. destruct (retry_fits P e x s n Y gs Bs a b R Small F Pos B Run C) as (j & m & H & i & v & W & EM & Cost).
   exists j,m,H,i,v. exact (conj W (conj (raw_merge _ _ _ _ _ _ EM) Cost)). }
 unfold retryBand in Raw. fold (scale P) in Raw.
 destruct (Z_le_gt_dec (15*chargeAt P x) (112*scale P)) as [Lo|Lo];[exact (Raw (or_introl Lo))|].
 destruct (Z_lt_ge_dec (chargeAt P x) (8*scale P+3*Z.of_nat P+12)) as [Low|High];[|apply Raw;right;lia].
 assert (U:middle P x) by (unfold middle;lia).
 destruct (middle_walk P h e x a b R Small U (Good U) C) as (i & v & W). exists a,b,G,i,v. exact (conj Run W).
Qed.
Theorem train_merge d x s n Y gs Bs a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> trainPrice d x -> x mod mZ (dh d)=dc d ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v, Crosses P s n Y gs Bs j m H /\
   merges P j m H rho v /\ costData P x rho v.
Proof.
 intros P e G D R (Pos & Max & Good) M.
 exact (train_fits P (dh d) e x s n Y gs Bs a b R (level_small d D) (level_fits d x D M) Pos Max (fun U => good_L _ _ _ (Good U))).
Qed.
End lin3e774_inside.

Module lin3v04_base.
Import lin3r_round lin3t_round lin3b1_jump lin3d25_train lin3d28_dd lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e20_asc
 lin3e20_zone lin3e27_merge lin3e525_tick lin3e212_cost lin3e774_residue lin3e28_merge lin3e772_res lin3e774_clock lin3e772_index lin3e767_cross lin3e38_sz
 lin3e35_kap lin3v04_land lin3e35_wok lin3e104_cst lin3e212_merge lin3e213_pair lin3e220_merge lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range
 lin3e772_merge lin3e774_land lin3e774_inside lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation fullMerge := lin3e450_end.fullMerge.
Local Opaque KR.
Theorem base_seed k r b :
  let P:=PK k in let h:=hK k in let T:=b*scale P-chargeAt P r in
  (3<=k)%nat -> r mod mZ h=clK k ->
  digits P h T /\ (0<=T -> goodE P h T).
Proof.
  intros P h T K R. pose proof (h_bd k K) as Hh. fold h in Hh.
  pose proof (P_l k K) as PL. fold P in PL. unfold lK in PL.
  pose proof (LpN_lin (k-1)) as Hl.
  assert (Size:(3*h+4<=P)%nat) by lia.
  set (M:=scale (S (S h))). set (A:=chargeAt P (clK k)).
  destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
  assert (W:mwin true P (k+4) h (Z.to_N (A mod M))=true) by exact (lin3e493_word.mwin_K k K).
  assert (F:T= -A+(b*v-r/mZ h)*M).
  { pose proof (Z.div_mod r (mZ h) ltac:(pose proof (mZ_pos h); lia)) as U.
    rewrite R in U. unfold T,A,chargeAt. rewrite V.
    assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
    rewrite Em. ring_simplify. lia. }
  assert (D:digits P h T).
  { split; [exact Size|]. set (x:=Tv (omK k)).
    destruct (lin3e493_window.phase k (hK k) (Z.of_N x) K ltac:(fold h P; lia)) as [q Q].
    change (A=q*M-(4*Z.of_N x+28)) in Q.
    exists (4*Z.of_N x+28),(b*v-r/mZ h-q). split.
    - rewrite F,Q. fold M. ring.
    - destruct (lin3e493_word.ordinary k K) as [(_ & _ & U & _) L].
      pose proof (proj2 (lin3e493_window.space k h K (proj1 Hh))) as S.
      apply N2Z.inj_le in U,L. apply N2Z.inj_lt in S.
      rewrite !N2Z.inj_add,!N2Z.inj_mul,!lin3e485_value.radix in U.
      rewrite !N2Z.inj_add,!N2Z.inj_mul,!lin3e485_value.radix in L.
      rewrite !N2Z.inj_add,!N2Z.inj_mul,!lin3e485_value.radix in S.
      fold x h in U,L. rewrite nat_N_Z in S. fold P in S.
      clear - U L S. unfold marginSize,scale. lia. }
  split; [exact D|]. intro X. split; [exact D|]. split; [exact X|].
  destruct (from_windowE P (k+4) h A T W ltac:(lia) X (ex_intro _ _ F)) as [S1 En].
  split; [exact S1|]. split; [|exact En].
  apply (from_windowE P (k+4) h A _ W ltac:(lia)).
  - pose proof (scale_pos (S (S P))); clear - X H; lia.
  - exists (b*v-r/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.

Lemma bill_ceiling n (HS:SzOK n) r :
 15*(12*Z.of_nat n+16+4*r)<=352*4^Z.of_nat n ->
 128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) true - psi (FE (PEof n) tE) 0 <
 4 * 4 ^ Z.of_nat (PEof n).
Proof.
 intro R. destruct (bill_form n HS r) as (A & P & Q & (L & EL) & E & F). cbv zeta in *. rewrite E. set (a:=4^Z.of_nat n) in *.
 pose proof (Z.mul_le_mono_nonneg_l (15*(12*Z.of_nat n+16+4*r)) (352*a-1) a ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma base_contact ka i t :
 let P:=PK ka in let x:=remT ka i (2+t) in
 (3<=ka)%nat -> arrival_data ka i t ->
 contactData P x (sixGap P-4)%N (exS P (Z.to_N x)) (exN P (Z.to_N x)).
Proof.
 intros P x K (Y & S1 & U & D). fold P x in Y,S1,U,D.
 pose proof (ample P (regP ka K)) as Am. unfold sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *.
 split;[exact S1|]. split;[lia|]. split;[lia|exact U].
Qed.
Theorem base_merge ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 15*deficit ka i (2+t)<=352*4^Z.of_nat (PK ka) -> fullMerge ka i t.
Proof.
 intros K V Data Max l w r W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 destruct Data as (Y & S1 & U & D).
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 set (a:=exS P (Z.to_N x)) in *. set (b:=exN P (Z.to_N x)) in *.
 assert (Good:middle P x -> goodL P (hK ka) (startT P x)).
 { intros [_ Hi]. apply goodE_L.
   destruct (base_seed ka x 8 K Mod) as [Dg Gd]. fold P in Dg,Gd.
   change (8*scale P-chargeAt P x) with (startT P x) in Dg,Gd. apply Gd.
   destruct (Z_le_gt_dec 0 (startT P x)) as [Ok|Neg];[exact Ok|].
   pose proof (scale_pos P) as Sp.
   pose proof (far_enough _ _ _ _ _ _ Dg (first_clock P (startT P x) ltac:(clear - Neg P Sp x;lia))
     ltac:(pose proof (proj1 Dg);(clear - H P x;lia)) ltac:(clear - Neg P x;lia)) as Far.
   unfold startT,marginSize in *. clear - Far Hi P x;lia. }
 assert (F:fits P x).
 { apply (window_fits true P (ka+4) (hK ka) (clK ka));[|exact Mod]. unfold offset. rewrite (D0_R P (regP ka K)). exact (lin3e493_word.mwin_K ka K). }
 destruct (train_fits P (hK ka) 4 x a b (sixGap P-4)%N [] [] a b (regP ka K) ltac:(clear;lia) F Y Max Good (crosses_nil _ _ _ _ S1) C)
   as (j & m & H & rho & v & (_ & _ & Run) & (I & Path) & OG & PE).
 exists rho,v. split;[exact I|]. split.
 { unfold demand,billM,lin3e212_merge.debit. fold P x.
   rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
   rewrite N.sub_diag,PE. reflexivity. }
 split;[exact OG|]. split.
 { unfold billM,lin3e212_merge.debit,sizeM. fold P x. rewrite p4_eq.
   exact (bill_ceiling P (szPL ka 0 K) x Max). }
 specialize (Run (ls l (btoks (blocks ka i t)))
    (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat (N.of_nat w)) *> r))).
 specialize (Path (N.of_nat w) (ls l (btoks (blocks ka i t))) r ltac:(clear - W;lia)).
 replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Path by (clear;lia).
 unfold before_merge,Arr,trainS. fold P x a b.
 unfold sixGap in Run. rewrite lin3e0_fastphi.LpF_eq in Run.
 exact (evstep_progress_trans _ _ _ _ Run Path).
Qed.
End lin3v04_base.

Module lin3v08_short.
Import lin3r_rules lin3e775_walk lin3e35_cst lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation ChSz := lin3e39_sz.ChSz.
Lemma short_cost_form n T : ChSz n -> shortCost n n T=shortE n n T+6*Z.of_nat n+12.
Proof.
 intros (_ & K1 & _). unfold shortCost. cbv zeta.
 replace (n+n+3)%nat with (S (2*n+2)) by lia.
 rewrite lin3e35_cst.psiE_gen.
 pose proof (lin3e35_cst.cOv_gen (2*n+2)) as C.
 replace (S (2*n+2)) with (2*n+3)%nat in C |- * by lia. rewrite K1 in C.
 clear - C;lia.
Qed.
End lin3v08_short.

Module lin3xd0_contact.
Import lin3e9_inv lin3e20_zone lin3e774_residue lin3e774_clock lin3e774_land lin3e774_third lin3e772_index lin3e38_sz lin3e35_kap lin3e38_lvl lin3e38_win
 lin3e38_k2 lin3x05_good.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Theorem root_seed k x b :
 let P:=PL k 1 in let h:=(k+5)%nat in let T:=b*scale P-chargeAt P x in
 (3<=k)%nat -> x mod mZ h=c2K k ->
 digits P h T /\ (0<=T -> good P h T).
Proof.
 intros P h T K R.
 pose proof (P2_ka k K) as J. change (Pnx (PK k)) with P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 set (M:=scale (S (S h))).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (D:digits P h T).
 { destruct (first_digit k x K R) as (d & z & E & L & U & H). fold P h M in E,L,U,H.
   split;[assumption|]. exists d,(z+(b-8)*v). split;[|exact (conj L (conj U H))].
   unfold T. unfold startT in E. rewrite V in E |- *. (clear - E J K M P Size h; nia). }
 split;[exact D|]. exact (good_at P h x _ b D R (mwin2_K k K)).
Qed.
End lin3xd0_contact.

Module lin3xd0_row.
Import lin3e15_ucls lin3e41_tow lin3e276_trail lin3r_round lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e11_inv lin3e20_asc lin3e34_tr lin3e525_tick
 lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz.
Local Open Scope Z_scope.
Definition shortScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\ 0<=x.
Lemma cross_short d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in let x:=lastPaid P r rs in
 shortScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b (L-ue (dcl d))%N /\ (ue (dcl d)<=4096)%N /\
 contactData P x (sixGap P-ue (dcl d)) a b /\ left_labels P rs r s n Bs.
Proof.
 intros P L x (D & Reg & Gap & Paid & _) S0 R.
 pose proof D as (HP & _ & Cl & LO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J).
 assert (K4:(4<=P)%nat) by (destruct Reg as [T _];unfold P;lia).
 fold P in Gap,Paid,J.
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 fold P in Q,X,Z0,V. change (last (newL P r rs) 0) with x in X,Z0.
 rewrite <-R in V.
 destruct Cl as (OK & Run & Bound).
 destruct (crossU_last (dcl d) P (gapsOf P rs) L s n G OK Run ltac:(lia) ltac:(lia) S0 V)
   as (Bs & a & b & HX & Hs1 & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite R in ERe,EU,EBl. rewrite Q in EBl. rewrite X in ERe,EU.
 assert (HL6:(126<=6*LpN P)%N) by (clear - K4;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia).
 assert (EL6:L=(6*LpN P)%N) by (unfold L;rewrite lin3e0_fastphi.LpF_eq;reflexivity).
 exists Bs,a,b. split;[exact HX|]. split;[clear - Bound;lia|]. split.
 - change (sixGap P) with L. split;[exact Hs1|]. split;[rewrite EL6;clear - Bound HL6;lia|].
   split;[|exact EU]. unfold gz in ERe. revert ERe. rewrite EL6.
   generalize (bOf (S P) a). revert HL6 Bound. generalize (LpN P),(ue (dcl d)). clear. intros. lia.
 - unfold left_labels. rewrite EBl,<-(KR_KU P ltac:(lia)). reflexivity.
Qed.
End lin3xd0_row.

Module lin3e775_law.
Import lin3r_rules lin3e9_unit lin3e775_seed lin3e775_clock.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition priceSeek p x := seek p (lowStart p x) (KR p-3*x+6).
End lin3e775_law.

Module lin3e777_child.
Import lin3e774_residue lin3e772_index.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition switchBand p x := 15*chargeAt p x<=472*scale p.
End lin3e777_child.

Module lin3exk_contact.
(* the shorter child at the root's contact, for the whole band 352 X < 15 A <= 472 X (X = 4^P, A = 12P+16+4x; to leading order 88/15 < x/X <= 118/15). For any level k >= 3. *)
Import lin3e9_unit lin3e774_residue lin3e774_clock lin3e767_cross lin3e9_inv lin3e35_kap lin3e772_index lin3e38_lvl lin3e38_win lin3e38_k2 lin3e775_drop
 lin3e525_tick lin3e775_base lin3e775_seed lin3e38_sz lin3b1_jump lin3e35_hcr lin3e774_land lin3r_rules lin3r13_psi.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma low_root P x a b e :
 let G:=(sixGap P-e)%N in RegSz P -> (e<=4096)%N -> 352*scale P<15*chargeAt P x ->
 contactData P x G a b ->
 lowAim P a G=lowStart P x /\ label a b=KR P-3*x+6 /\ (a<=LpN (S P))%N /\ (0<=lowStart P x -> (2<=a)%N).
Proof.
 intros G R E0 High C. destruct C as (Ha & Hg & B & U).
 pose proof (ample P R) as Am. pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 pose proof (proj1 R) as Big. pose proof (LpN_lin P) as LB. unfold scale in High.
 assert (J:Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e).
 { unfold G,sixGap in B. unfold sixGap in Am. rewrite lin3e0_fastphi.LpF_eq in B,Am. lia. }
 split.
 - unfold lowAim,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(lia)),(proj1 (proj2 R)).
   rewrite (KR_R _ R) in B. lia.
 - split;[unfold label;lia|]. split.
   + destruct (N.le_gt_cases a (LpN (S P)));[lia|].
     pose proof (proj2 (bank_comparison P a x e R Ha J) ltac:(lia)) as F.
     unfold edgeAt in F. pose proof (N2Z.is_nonneg e). lia.
   + intro Pos. unfold lowStart,scale,chargeAt in Pos.
     pose proof (lin3e16_turn.bOf_psi _ _ Ha) as E. rewrite J in E.
     rewrite (psiO_R P R),uE_zero,(cQ_R P R),(KR_R P R) in E.
     unfold psi at 1 in E. lia.
Qed.
Theorem root_shift k x b : let P:=PL k 1 in let h:=(k+5)%nat in let T:=b*scale P-chargeAt P x in
 (3<=k)%nat -> x mod mZ h=c2K k -> digits P h T /\ (0<=T -> good P h T).
Proof. exact (lin3xd0_contact.root_seed k x b). Qed.
End lin3exk_contact.

Module lin3xd0_room.
Import Individual62 lin3e35_kap lin3e38_sz lin3e39_sz lin3v07_zero lin3b1_jump lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma bnE_form P : lin3e39_sz.ChSz P -> 1<=P -> (Z.of_N (lin3v07_zero.bnE (2*P+2))=8*Z.of_N (lin3b1_jump.LpN (2*P+2))+2-3*Z.of_nat (2*P+2))%Z.
Proof.
 intros (_ & K1 & _) P1. set (p:=2*P+2).
 assert (E:lin3e35_kap.kapG 1 (S p)=(N.of_nat (S p)-1)%N) by (replace (S p) with (2*P+3) by (unfold p;clear;lia);exact K1).
 change (lin3e35_kap.kapG 1 (1+p)=(N.of_nat (S p)-1)%N) in E.
 pose proof (lin3e35_kap.LpN_lin p) as D.
 rewrite lin3e35_kap.kapG_split in E by (clear - D P1;unfold p in *;lia).
 change (1+lin3e35_kap.kapG 2 p=N.of_nat (S p)-1)%N in E.
 pose proof (lin3e106_cons.Nfz_kap p ltac:(unfold p;clear;lia)) as F.
 unfold lin3v07_zero.bnE. rewrite lin3b1_jump.LpN_eq. clear - E F. lia.
Qed.
Local Open Scope Z_scope.
End lin3xd0_room.

Module lin3xt9_core.
(* What the visit that ends in a shorter child needs. A climber of size P with price x meets the slot of a row whose six-gap is short by e, with 352 X <
   15 A <= 472 X (X = 4^P, A = chargeAt P x = 12P+16+4x; to leading order 88/15 < x/X <= 118/15). The register size P, the digit count h and the price x
   are variables; no route, level or residue enters. *)
(* The slot met at price x: the six-gap is short by e <= 4096, the climber (a, b) is that of lin3e767_cross.contactData. *)
Import lin3e767_cross lin3e35_kap lin3e38_k2 lin3e525_tick lin3e38_sz lin3r_rules.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition ddSlot P x e a b := (e<=4096)%N /\ contactData P x (sixGap P-e) a b.
End lin3xt9_core.

Module lin3xu2_fall.
(* The cascade for every strip index j.
   later j q n T v : from a dropped marker v (register size q, n train markers ahead, value T < 0), j more drops: the markers left and the final state.
   The machine does it, any j: lin3xu9_cast.later_runG.
   later_closed : the final marker index and value are those of `seek` started from the seed raised by `raise q j` (strip j = strip 0 at a lowered price).
   shortEnd     : from the last dropped marker the shorter child is built; lin3xu9_cast.short_endG.
   place_end    : or the register falls as a whole train of its own size (value T <= -(8 LpN q + 6)). *)
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_inv lin3e12_ret
 lin3e12_place lin3e17_abs lin3e17_val lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death lin3e35_hcr lin3e35_kap lin3e35_cst
 lin3e38_sz lin3e774_residue lin3e775_drop lin3e775_base lin3e775_clock lin3e775_bill lin3e775_finish lin3e775_walk lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
Fixpoint later (j q n:nat) (T v:Z) : list Z * (nat*nat*Z*Z) :=
 match j with
 | O => ([],(q,n,T,v))
 | S i => let '(u,Y,w):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
          let '(ws,f):=later i (q-1+(n-u)) u Y w in (v::ws,f)
 end.
Definition leftOf (ws:list Z) : list N := rev (map Z.to_N ws).

Lemma seek_stop n : forall T v,let '(u,Y,_):=seek n T v in u=O \/ Y<0.
Proof. induction n as [|n IH];intros T v;cbn [seek];[left;reflexivity|]. destruct (Z.ltb_spec T 0);[right;assumption|apply IH]. Qed.
Lemma seek_again u Y w : u=O \/ Y<0 -> fst (seek u Y w)=(u,Y).
Proof. intros [E|N];[subst u;reflexivity|]. destruct u;cbn [seek];[reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) N). reflexivity. Qed.
Theorem later_closed j : forall q n T v,(j<=q)%nat -> n=O \/ T<0 ->
 let '(ws,(q1,u,Y,w)):=later j q n T v in
 (u,Y)=fst (seek n (T+raise q j) 0) /\ q1=(q-j+(n-u))%nat.
Proof.
 induction j as [|j IH];intros q n T v J Neg.
 - cbn [later raise]. rewrite Z.add_0_r,(seek_again _ _ _ Neg). split;[reflexivity|lia].
 - cbn [later raise].
   pose proof (seek_shift (raise (q-1) j) (raise_nonneg _ _) n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) 0) as Sh.
   pose proof (seek_stop n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as St.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   specialize (IH (q-1+(n-u0))%nat u0 Y0 w0 ltac:(lia) St).
   pose proof (seek_le u0 (Y0+raise (q-1+(n-u0)) j) 0) as Lu.
   destruct (later j (q-1+(n-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as [E Q]. rewrite <-E in Lu. cbn [fst] in Lu. split;[|(clear - J Le Lu Q;lia)].
   rewrite E. rewrite (raise_scale (n-u0) j (q-1)) by lia.
   rewrite Z.mul_1_r in Sh. rewrite Z.add_assoc,Sh. reflexivity.
Qed.

(* the last marker: the shorter child *)
Definition shortEnd q n T v := exists i m,bill q n T true (T+scale (S q)) i m /\
 forall g l rr,(4100<=g)%N -> freshAt q n T v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Lemma short_cost P q n T i m :
 (q+n<=2*P)%nat -> bill q n T true (T+scale (S q)) i m ->
 shortCost q n T<=256*scale P*scale P+18*Z.of_nat P+40.
Proof.
 intros J (I & _ & V). fold (shortE q n T) in V. unfold shortCost. cbv zeta.
 replace (q+n+3)%nat with (S (q+n+2)) in * by lia.
 pose proof (pow4_L (S (q+n+2))) as L. fold (scale (S (S (q+n+2)))) in L.
 assert (B:scale (S (S (q+n+2)))<=scale (4+(P+P))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 rewrite !scale_add in B. change (scale 4) with 256 in B.
 rewrite psiE_gen. pose proof (kapG_le 1 (q+n+2)). pose proof (proj1 (cOv_spec (S (q+n+2)))).
 unfold psi in V. nia.
Qed.

(* the last marker: the register falls as a train of its own size q in front of the n old markers *)
Theorem place_end p q n T v l Bs g R :
 (1<=q<=2*p)%nat -> (1<=n)%nat -> T< -marginSize p -> T+8*Z.of_N (LpN q)+6<=0 -> 6<=v -> ge2 Bs ->
 freshAt q n T v (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (N.of_nat (6*Lp q+2)) (trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) (runsA n (Some g) R))).
Proof.
 intros Q N1 M Fall V6 HB. pose proof (reserve_big p q T ltac:(lia) M) as Rs.
 set (Rt:=runsA n (Some g) R).
 assert (E:End24 (Z.to_N v::Bs) (q-1) (freshN q) 2 (Z.to_N (reserve q T)) (den Rt 0inf) (Z.to_N v::Bs) (N.of_nat (6*Lp q+2))
    (trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) Rt))).
 { pose proof (UKg_gen q ltac:(lia)) as K. unfold UKg in K. change (lin3e9_inv.kap q) with (kapG 3 q) in K.
   unfold reserve in Rs |- *.
   refine (E_free (Z.to_N v::Bs) q (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8-Uout q) (Z.to_N (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8)) _ Rt ltac:(lia) _ _ _);lia. }
 destruct (end24_run l _ _ _ _ _ _ _ _ _ E ltac:(constructor;[lia|exact HB])) as (Run & _ & _).
 unfold Arr in Run. unfold freshAt.
 change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs) in Run. rewrite ls_app3 in Run.
 replace (S (q-1)) with q in Run by lia. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) in Run by lia.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Run by lia.
 replace (N.to_nat (freshN q)) with (2*Lp q-2)%nat in Run by (pose proof (fresh_block q);lia). rewrite child_entry in Run by lia.
 unfold Rt in Run at 1. rewrite denA_some in Run by lia. exact Run.
Qed.
End lin3xu2_fall.

Module lin3xu2_core.
(* The cascade as one part of a visit, for every strip index j. A climber of size P with price x meets the slot of a row. X = 4^P, A = chargeAt P x, w =
   15A/X.
   Strip j (`onStrip`, edges in `strip_edges`): (512 - 160/4^j) X < 15A <= (512 - 40/4^j) X, that is 352..472 (j = 0), 472..502, 502..509.5,
   509.5..511.375, ... -> 512.
   The visit leaves j + 1 markers, the token and the word WOv(2P+3-j). The marker index n and the value T are those of lin3e775_law.priceSeek at the
   lowered price x - (raise P j)/4 = x - (8X/3)(1 - 4^-j) (`lowered_seed`), and so is the token (`token_down`).
   There are two entries: lin3xu9_cast.visitBG from the contact inside the slot (lin3xt9_core.ddSlot; needs 4x <= KR, w <= about 480) and lin3xu9_cast.visitHG from the contact
   behind the surviving six-gap marker (`highSlot`; w > about 480), where the first two labels change places. No route or level enters. *)
(* Numbers. *)
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3d28_dd lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e20_zone lin3e35_kap lin3e38_sz
 lin3e772_index lin3e774_residue lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3e775_walk lin3xu2_seed lin3xu2_fall.
Local Open Scope Z_scope.
Local Opaque KR.
Definition onStrip P j x := 15*(lowStart P x+raise P j)<8*scale P /\ 8*scale P<=15*(lowStart P x+raise P (S j)).
Theorem strip_edges P j x : (j<=P)%nat ->
 onStrip P j x <-> (512*scale j-160)*scale P<15*chargeAt P x*scale j<=(512*scale j-40)*scale P.
Proof.
 intro J. unfold onStrip,lowStart.
 pose proof (raise_closed j P ltac:(lia)) as A. pose proof (raise_closed (S j) P ltac:(lia)) as B.
 pose proof (scale_pos j) as Q. replace (S P-S j)%nat with (P-j)%nat in B by lia. replace (S P-j)%nat with (S (P-j)) in A by lia.
 rewrite !scaleS in *. pose proof (scale_add j (P-j)) as E. replace (j+(P-j))%nat with P in E by lia.
 set (u:=scale (P-j)) in *. set (X:=scale P) in *. set (y:=scale j) in *.
 assert (F1:(512*y-160)*X=(512*X-160*u)*y) by (rewrite E;ring).
 assert (F2:(512*y-40)*X=(512*X-40*u)*y) by (rewrite E;ring).
 rewrite F1,F2,<-(Z.mul_lt_mono_pos_r y),<-(Z.mul_le_mono_pos_r _ _ y) by exact Q. split;intros [H1 H2];split;lia.
Qed.
Definition lowered P j x := x-raise P j/4.
Theorem lowered_seed P j x : lowStart P (lowered P j x)=lowStart P x+raise P j.
Proof.
 assert (E:exists c,raise P j=4*c).
 { generalize P. induction j as [|j IH];intro p;cbn [raise];[exists 0;reflexivity|].
   destruct (IH (p-1)%nat) as [c C]. exists (2*scale p+c). rewrite C,scaleS. ring. }
 destruct E as [c C]. unfold lowered,lowStart,chargeAt. rewrite C,(Z.mul_comm 4 c),Z.div_mul by lia. ring.
Qed.
Theorem token_down q n T : (2<=q+n)%nat -> shortToken q n T=shortToken (S q) n T.
Proof.
 intro H. unfold shortToken,shortE,evenValue,afterValue. change (Z.of_nat (hdd true)) with 0.
 replace (S q+n-2)%nat with (S (q+n-2)) by lia. rewrite !scaleS.
 assert (E:scale n*scale q=16*scale (q+n-2)).
 { change 16 with (scale 2). rewrite <-!scale_add. f_equal. lia. }
 set (c:=6*Z.of_N (LpN n)-6).
 replace (scale n*(T+4*(4*scale q)+6*Z.of_N (LpN n)-6)) with (scale n*(T+c)+16*(scale n*scale q)) by (unfold c;ring).
 replace (scale n*(T+4*scale q+6*Z.of_N (LpN n)-6)) with (scale n*(T+c)+4*(scale n*scale q)) by (unfold c;ring).
 rewrite E. lia.
Qed.
Theorem token_strip P n T j : (n<=P)%nat -> (j<=P)%nat -> (2<=P)%nat -> shortToken (P-j+(P-n)) n T=shortToken (P+(P-n)) n T.
Proof.
 intros N J P2. induction j as [|j IH];[rewrite Nat.sub_0_r;reflexivity|].
 rewrite <-IH by lia. rewrite token_down by lia. f_equal. lia.
Qed.

(* The fall, from the two entries. *)
Definition cascade P j x := let '(n,T,v):=priceSeek P x in later j (P+(P-n)) n T v.
Definition cascadeH P i x := let '(n,T,v):=seek P (lowStart P x+2*scale (S P)) (KR P-3*x+6) in later i (P-1+(P-n)) n T v.
Definition sixLabel P := 6*Z.of_N (LpN P)+2.
Definition fallsTo P j x ws q n T v :=
 length ws=j /\ Forall (fun m=>6<=m) ws /\ 6<=v /\ (1<=n<=P)%nat /\ (q+n=P+P-j)%nat /\ T< -marginSize P /\ (n,T)=fst (priceSeek P (lowered P j x)).
Lemma price_label P x v : fst (priceSeek P x)=fst (seek P (lowStart P x) v).
Proof. unfold priceSeek. apply seek_label. Qed.

(* the register stands in its upper half here (a is near 2 LpN P), so only the value below zero is asked, not the lower head digit *)
Definition highSlot P x a b G := (6<=G)%N /\ (a<=2*LpN P)%N /\ lowStart P x+2*scale (S P)<0 /\
 lowAim (P-1) a G=lowStart P x+2*scale (S P) /\ label a b=KR P-3*x+6.
Lemma seek_neg n T v : T<0 -> seek n T v=(n,T,v).
Proof. intro H. destruct n as [|n];cbn [seek];[reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.

(* The ends. *)
Lemma reseed_raise P h x i : forall r s,(h+i<=r)%nat -> reseed P h x s -> reseed P h x (s+raise r i).
Proof.
 induction i as [|i IH];intros r s H R;cbn [raise];[rewrite Z.add_0_r;exact R|].
 rewrite Z.add_assoc. apply IH;[lia|]. apply reseed_add;[exact R|lia].
Qed.
(* `start g l rr` reaches the shorter child whose bill is that of (q, n, T), behind the markers ws and v *)
Definition childOf (start:side -> side -> Q*tape) ws q n T v := exists i m,bill q n T true (T+scale (S q)) i m /\
 forall g l rr,(4100<=g)%N -> start l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g (ls l (btoks (leftOf ws))) rr.

(* the other end: past the limit 512 X the register falls as a whole train of its own size.
   `fellAll`: the value after the last drop is below the cost of the whole train. *)
Definition fellAll q T := T+8*Z.of_N (LpN q)+6<=0.
Definition placeTape q n T g R := trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) (runsA n (Some g) R)).
End lin3xu2_core.

Module lin3xu9_cast.
(* The cascade for any residue of the price: in place of the hypothesis `windowed` (digits of the price of
   a root or a row) stands `fam` over a parameter Rq with lin3xu9_res.Residue. Rq = good gives the theorems for roots and rows (`fam_windowed`), Rq =
   goodE those for a stop. *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3xu9_res lin3e775_mark lin3r_rules lin3r_round
 lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_psi lin3e17_word lin3e17_abs
 lin3e17_val lin3e20_asc lin3d27_death lin3e774_switch lin3e772_res lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock
 lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Opaque KR.
Lemma digits_h p h x : digits p h x -> (2<=h)%nat.
Proof.
 intros (_ & d0 & z0 & _ & _ & _ & M). destruct h as [|[|h]];[| |lia];exfalso;unfold marginSize in M;[change (scale 0) with 1 in M|change (scale 1) with 4 in M];lia.
Qed.
Definition fam (Rq:nat->nat->Z->Prop) P h x := forall s,reseed P h x s -> seedG Rq P h s.
Definition famAt (Rq:nat->nat->Z->Prop) p h s := forall c r,(h<r)%nat -> seedG Rq p h (s+c*scale (S r)).
Lemma fam_all Rq P h x s : fam Rq P h x -> reseed P h x s -> famAt Rq P h s.
Proof. intros W R c r H. exact (W _ (reseed_add P h x s c r R H)). Qed.
Lemma fam_windowed P h x : windowed P h x -> fam good P h x.
Proof. intros W s R. exact (window_seed P h x s W R). Qed.
Section Cast.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Local Notation fam := (fam Rq).
Local Notation famAt := (famAt Rq).
Local Notation fam_all := (fam_all Rq).
Theorem seek_lowG p h x r :
 seedG Rq p h x -> (h<r<=p)%nat ->
 forall n t q a b G,
 let T:=lowAim q a G in
 track p x t n T -> q=(r+t)%nat -> (h<n)%nat -> T<scale (S (S q)) ->
 (a<=LpN (S q))%N -> (6<=G)%N -> (0<=T -> (2<=a)%N) ->
 let '(u,Y,v):=seek n T (label a b) in
 halted p h x r u Y v /\
 forall l rr,pos q a b G n l rr -[tm]->* freshAt (r+(p-u)) u Y v l rr.
Proof.
 intros Sd R0. pose proof (proj1 Sd) as D. pose proof (digits_h _ _ _ D) as H2h. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t q a b G T C Q H Cap B F I;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   pose proof (reserve_big p q T ltac:(lia) N0) as Rs.
   replace (p-S n)%nat with t by lia. split.
   + unfold halted. replace (p-S n)%nat with t by lia. replace (r+t)%nat with q by lia.
     split;[lia|]. split;[exact C|]. split;[exact N0|]. split;[unfold label;lia|]. split;[exact Rs|].
     apply child_shift;(clear - H2h Q R0 Rs T;lia).
   + replace (r+t)%nat with q by lia. exact (low_descent q a b G (S n) ltac:(lia) ltac:(lia) F ltac:(fold T;lia)).
 - pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [J Left].
   destruct (rs_land Rq HR p h x t (S n) (S q) T Sd (proj1 C) ltac:(lia) (conj A Cap)) as (w & Hit).
   destruct (low_mark q n a b G w ltac:(clear - H2h Q R0;lia) ltac:(clear - H2h J Size Sum;lia) (conj (I A) B) F Hit)
      as (i & j & R & E & Pay & Run). fold T in E,Pay.
   assert (C1:track p x (S t) n (lowAim (S q) i (nextG n))).
   { rewrite E. exact (track_next _ _ _ _ _ C). }
   assert (F1:(6<=nextG n)%N) by (unfold nextG;pose proof (LpN_ge5 n ltac:(lia));lia).
   pose proof (IH (S t) (S q) i j (nextG n) C1 ltac:(clear - Q;lia) ltac:(clear - Left;lia)
      ltac:(rewrite E,(scaleS (S (S q)));pose proof (scale_pos (S n));(clear - Cap H0 T;lia)) (proj2 R) F1 (fun _=>proj1 R)) as Z.
   cbv zeta in Z. rewrite E,Pay in Z.
   destruct (seek n (4*T-2*scale (S n)) (label a b+3*T)) as [[u Y] v].
   destruct Z as [Cert Path]. split;[exact Cert|].
   intros l rr. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ (Run l rr)) (Path l rr)).
Qed.

Theorem wrapG p h x r :
 seedG Rq p h x -> (2<=h<r /\ r<=p)%nat -> 15*(x+scale (S r))<8*scale p ->
 forall n t M w G c,
 track p x t n (aim w G) -> M=(r+t)%nat -> (h<n)%nat -> aim w G<scale (S M) ->
 okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 exists t1 n1 a b g,let q:=(r-1+t1)%nat in let T1:=lowAim q a g in
 track p (x+scale (S r)) t1 n1 T1 /\ (h<n1)%nat /\ T1<scale (S (S q)) /\ (2<=a<=LpN (S q))%N /\ (6<=g)%N /\
 seek n (aim w G+scale (S M)) (fullLabel M w c)=seek n1 T1 (label a b) /\
 forall l rr,fullAt w c G n l rr -[tm]->* pos q a b g n1 l rr.
Proof.
 intros Sd R0 Top. pose proof (proj1 Sd) as D.
 induction n as [|n IH];intros t M w G c C E H Cap K L I F;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   destruct (wrap_now p M w G c (S n) ltac:(lia) K L I F N0) as (a & b & g & A & Hg & V & Lb & Run).
   exists t,(S n),a,b,g. cbv zeta. replace (r-1+t)%nat with (M-1)%nat by lia. replace (S (M-1)) with M by lia.
   rewrite V,Lb. split.
   + pose proof (track_shift _ _ _ _ _ _ C Top) as Z. rewrite <-scale_add in Z.
     replace (t+S r)%nat with (S M) in Z by lia. exact Z.
   + split;[exact H|]. split;[lia|]. split;[exact A|]. split;[exact Hg|]. split;[reflexivity|exact Run].
 - assert (A:0<=aim w G) by lia.
   pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [_ Left].
   assert (Big:(2<=M)%nat) by lia.
   destruct (rs_land Rq HR p h x t (S n) M _ Sd (proj1 C) ltac:(lia) (conj A Cap)) as [Z Hit].
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (LpN_ge5 n ltac:(lia)) as L5.
   assert (Y:aim Z (nextG n)=4*aim w G-2*scale (S n)).
   { unfold nextG,aim in *. unfold scale. pose proof (pow4_L n). lia. }
   assert (Run:forall l rr,exists c1,(N.of_nat c1+cellsW Z=c+cellsW w+G+4)%N /\
     fullAt w c G (S n) l rr -[tm]->+ fullAt Z (N.of_nat c1) (nextG n) n l rr).
   { intros l rr. destruct (mark M true w Z G (N.to_nat (6*LpN n)) l (N.to_nat c) (trainR (map N.to_nat (dtsN n)) rr)
        K L Big I F ltac:(lia) Hit) as (c1 & Price & Step).
     exists c1. rewrite N2Nat.id in Price. split;[exact Price|].
     unfold fullAt,nextG. rewrite Nat2N.id. cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
     replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in Step by lia. exact Step. }
   destruct (Run 0inf 0inf) as (c1 & Price & _).
   assert (Lb:fullLabel (S M) Z (N.of_nat c1)=fullLabel M w c+3*(aim w G+scale (S M))).
   { pose proof (idx3 w (okG_fex w K)) as X1. pose proof (idx3 Z (okG_fex Z Ok)) as X2. rewrite L in X1. rewrite Lz in X2.
     pose proof (pow4_L M) as P1. pose proof (pow4_L (S M)) as P2. fold (scale (S M)) in P1. fold (scale (S (S M))) in P2.
     rewrite scaleS in P2. rewrite LpN_S in *. unfold aim in V |- *. unfold fullLabel. rewrite LpN_S. lia. }
   assert (C1:track p x (S t) n (aim Z (nextG n))) by (rewrite Y;exact (track_next _ _ _ _ _ C)).
   destruct (IH (S t) (S M) Z (nextG n) (N.of_nat c1) C1 ltac:(lia) ltac:(lia)
     ltac:(rewrite Y,(scaleS (S M));pose proof (scale_pos (S n));lia) Ok Lz Iz ltac:(unfold nextG;lia))
     as (t1 & n1 & a & b & g & Tr & Hn & Cp & Ha & Hg & Sk & Path).
   exists t1,n1,a,b,g. cbv zeta in *. split;[exact Tr|]. split;[exact Hn|]. split;[exact Cp|]. split;[exact Ha|]. split;[exact Hg|]. split.
   + rewrite <-Sk. cbn [seek]. rewrite (proj2 (Z.ltb_ge _ 0)) by (pose proof (scale_pos (S M));(clear - A H0;lia)).
     rewrite Y,Lb,(scaleS (S M)). f_equal. ring.
   + intros l rr. destruct (Run l rr) as (c2 & P2 & S2). replace c2 with c1 in S2 by lia.
     exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ S2) (Path l rr)).
Qed.

Theorem next_dropG p h s r n T v0 :
 (forall c,seedG Rq p h (s+c*scale (S r))) ->
 (2<=h /\ S h<r<=p)%nat -> halted p h s r n T v0 -> 15*(s+2*scale (S r))<8*scale p ->
 let q:=(r+(p-n))%nat in
 let '(u,Y,v):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
 halted p h (s+2*scale (S r)) (r-1) u Y v /\
 forall l rr,freshAt q n T v0 l rr -[tm]->* freshAt (r-1+(p-u)) u Y v (ls l [2%nat;Z.to_nat v0]) rr.
Proof.
 intros Seeds R0 St Top q. unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & Aim).
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & Id & Ip & _).
 pose proof (scale_pos (S r)) as Sp.
 pose proof (Seeds 1) as D1. rewrite Z.mul_1_l in D1.
 pose proof (Seeds 2) as D2.
 assert (T1:track p (s+scale (S r)) (p-n) n (aim (childWord q) (Z.to_N (reserve q T)))).
 { rewrite Aim. pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(lia)) as Z. rewrite <-scale_add in Z.
   replace (p-n+S r)%nat with (S q) in Z by (unfold q;lia). exact Z. }
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 destruct (wrapG p h (s+scale (S r)) r D1 ltac:(clear - R0;lia) ltac:(clear - Top;lia) n (p-n) q (childWord q) (Z.to_N (reserve q T)) 2 T1 eq_refl
   ltac:(clear - L;lia) ltac:(rewrite Aim;(clear - N1 q;lia)) Ok Len Ip ltac:(clear - Id Ip Rs q;lia)) as (t1 & n1 & a & b & g & Tr1 & Hn & Cp & Ha & Hg & Sk & Path).
 cbv zeta in *.
 replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) in Tr1 by ring.
 pose proof (seek_lowG p h (s+2*scale (S r)) (r-1) D2 ltac:(lia) n1 t1 _ a b g Tr1 eq_refl Hn Cp (proj2 Ha) Hg (fun _=>proj1 Ha)) as Z.
 cbv zeta in Z. rewrite <-Sk in Z. rewrite Aim in Z.
 replace (fullLabel q (childWord q) 2) with (6*Z.of_N (LpN q)+2) in Z.
 2:{ unfold fullLabel. rewrite Id. pose proof (LpN_ge5 q ltac:(unfold q;lia)). lia. }
 replace (T+scale (S q)+scale (S q)) with (T+2*scale (S q)) in Z by ring.
 destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u Y] v].
 destruct Z as [Cert Run]. split;[exact Cert|]. intros l rr.
 eapply evstep_trans;[|exact (Run _ rr)].
 unfold freshAt. pose proof (Path (ls l [2%nat;Z.to_nat v0]) rr) as Q. unfold fullAt in Q.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Q by lia. exact Q.
Qed.

Lemma famAt_up p h s r : famAt p h s -> (S h<r)%nat -> famAt p h (s+2*scale (S r)).
Proof.
 intros A H c r' H'. destruct (Nat.le_ge_cases r r') as [L|L].
 - destruct (scale_div (S r) (S r') ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2+c*v)*scale (S r)) by (rewrite V;ring).
   apply A;lia.
 - destruct (scale_div (S r') (S r) ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2*v+c)*scale (S r')) by (rewrite V;ring).
   apply A;lia.
Qed.

Theorem later_runG p h : (2<=h)%nat -> forall j r s n T v,
 famAt p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> 15*(s+raise r j)<8*scale p ->
 let '(ws,(q1,u,Y,w)):=later j (r+(p-n)) n T v in
 halted p h (s+raise r j) (r-j) u Y w /\ q1=(r-j+(p-u))%nat /\ (u<=n)%nat /\ length ws=j /\ Forall (fun m=>6<=m) ws /\
 forall l rr,freshAt (r+(p-n)) n T v l rr -[tm]->* freshAt q1 u Y w (ls l (btoks (leftOf ws))) rr.
Proof.
 intro H2. induction j as [|j IH];intros r s n T v Sd R0 St Top.
 - cbn [later raise]. rewrite Z.add_0_r,Nat.sub_0_r. split;[exact St|]. split;[reflexivity|]. split;[lia|]. split;[reflexivity|].
   split;[constructor|]. intros l rr. apply evstep_refl.
 - cbn [later]. cbn [raise] in Top |- *. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (next_dropG p h s r n T v (fun c=>Sd c r ltac:(lia)) ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 Run1].
   assert (V6:6<=v) by (unfold halted in St;tauto).
   assert (Bn:(n<=p)%nat) by (unfold halted in St;lia).
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (famAt_up p h s r Sd ltac:(lia)) ltac:(lia) St1 ltac:(lia)).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;lia).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as (St2 & Q1 & Lu & Len & All & Run2).
   replace (s+(2*scale (S r)+raise (r-1) j)) with (s+2*scale (S r)+raise (r-1) j) by ring.
   replace (r-S j)%nat with (r-1-j)%nat by lia.
   split;[exact St2|]. split;[exact Q1|]. split;[lia|]. split;[cbn [length];(clear - H2 Le Len Lu R0;lia)|]. split;[constructor;assumption|].
   intros l rr. eapply evstep_trans;[apply Run1|].
   unfold leftOf in *. cbn [map rev]. rewrite btoks_app,ls_app3.
   replace (ls l (btoks [Z.to_N v])) with (ls l [2%nat;Z.to_nat v]) by (cbn [btoks flat_map app];do 3 f_equal;lia).
   apply Run2.
Qed.

Theorem short_endG p h s r n T v :
 (2<=h)%nat -> famAt p h s -> (h<r<=p)%nat -> halted p h s r n T v -> 8*scale p<=15*(s+2*scale (S r)) ->
 shortEnd (r+(p-n)) n T v.
Proof.
 intros H2 Sd R0 St Slope. set (q:=(r+(p-n))%nat). unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & A).
 pose proof (scale_pos p) as Sp.
 pose proof (Sd 0 r ltac:(lia)) as S0. rewrite Z.mul_0_l,Z.add_0_r in S0. pose proof (proj1 S0) as D0.
 pose proof (Sd 1 r ltac:(lia)) as S1. rewrite Z.mul_1_l in S1.
 destruct (Sd 2 r ltac:(lia)) as [_ G2]. specialize (G2 ltac:(clear - Slope Sp;lia)).
 assert (Size:(4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N).
 { destruct D0 as (_ & d0 & z0 & _ & _ & _ & M). apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia. }
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & _ & Id & _).
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 set (g0:=Z.to_N (reserve q T)) in *.
 assert (Eg:Z.to_nat (reserve q T)=N.to_nat g0) by (unfold g0;lia).
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N g0= -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold g0. rewrite Z2N.id by lia. unfold reserve. lia. }
 assert (Up:scale (p-n)*scale (S r)=scale (S q)) by (rewrite <-scale_add;f_equal;unfold q;lia).
 destruct (Z_le_gt_dec (8*scale p) (15*(s+scale (S r)))) as [Hi|Lo].
 - pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr) Hi) as Sl. rewrite Up in Sl.
   assert (Sh:shiftG Rq p h s r) by (split;[lia|exact (conj S0 (proj2 S1 ltac:(lia)))]).
   destruct (rs_low Rq HR p h s r (p-n) n q T Sh (proj1 Tr)
     eq_refl ltac:(lia) Sl N1) as [Pos Cl].
   destruct (finish_closed p h q n T true (T+scale (S q)) (childWord q) g0 2 v ltac:(lia) Size ltac:(unfold q;lia)
     ltac:(unfold q;lia) Ok Len Id ltac:(unfold g0;lia) A Pos Cl ltac:(change (hdd true) with O;lia)) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
 - pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(lia)) as Tr1. rewrite Up in Tr1.
   pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr1) ltac:(lia)) as Sl. rewrite Up in Sl.
   assert (G3:Rq p h (s+scale (S r)+scale (S r))) by (replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) by ring;exact G2).
   assert (Sh:shiftG Rq p h (s+scale (S r)) r) by (split;[lia|exact (conj S1 G3)]).
   assert (J:through h q n (childWord q) g0).
   { refine (run_shortG Rq p h _ r HR Sh n (p-n) q (childWord q) g0 _ eq_refl ltac:(lia) Ok Len Id
       ltac:(unfold g0;lia) _ _).
     - rewrite A. exact (proj1 Tr1).
     - rewrite A. exact Sl.
     - rewrite A. clear - N1 q;lia. }
   destruct (finish_switch p h q n T _ (childWord q) g0 2 v ltac:(clear - H2 L;lia) Size ltac:(unfold q;(clear - H2 R0 Rs q;lia)) ltac:(unfold q;(clear - L R0 Rs q;lia))
     ltac:(unfold g0;(clear - Rs q;lia)) A J B) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
Qed.

Lemma cascade_runG P h x j a b G :
 (2<=h)%nat -> fam P h x -> (h+j<P)%nat -> 15*(lowStart P x+raise P j)<8*scale P ->
 lowAim P a G=lowStart P x -> label a b=KR P-3*x+6 -> (a<=LpN (S P))%N -> (0<=lowStart P x -> (2<=a)%N) -> (6<=G)%N ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 halted P h (lowStart P x+raise P j) (P-j) n T v /\ q=(P-j+(P-n))%nat /\ fallsTo P j x ws q n T v /\
 forall l rr,pos P a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top E U B I G6. pose proof (raise_nonneg j P) as Rn.
 pose proof (W _ (reseed_start P h x)) as Sd.
 assert (Tr:track P (lowStart P x) 0 P (lowAim P a G)) by (rewrite E;apply track_first;lia).
 assert (Cap:lowAim P a G<scale (S (S P))) by (rewrite E,!scaleS;pose proof (scale_pos P);lia).
 pose proof (seek_lowG P h _ P Sd ltac:(lia) P O P a b G Tr ltac:(lia) ltac:(lia) Cap B G6 ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F. unfold cascade.
 pose proof (seek_stop P (lowStart P x) (KR P-3*x+6)) as Stp. unfold priceSeek in *.
 pose proof (seek_shift (raise P j) Rn P (lowStart P x) (KR P-3*x+6) 0) as Sh.
 destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 destruct F as [St Run].
 pose proof (later_runG P h H2 j P (lowStart P x) n0 T0 v0 (fam_all P h x _ W (reseed_start P h x)) ltac:(lia) St Top) as L.
 pose proof (later_closed j (P+(P-n0)) n0 T0 v0 ltac:(lia) Stp) as C.
 destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[exact Len|]. split;[exact All|]. split;[tauto|]. split;[lia|]. split;[lia|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite Sh,(raise_scale (P-n0) j P) by lia. reflexivity.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.

Lemma cascadeH_runG P h x i a b G :
 (2<=h)%nat -> fam P h x -> (h+S i<P)%nat -> 15*(lowStart P x+raise P (S i))<8*scale P -> highSlot P x a b G ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 halted P h (lowStart P x+raise P (S i)) (P-S i) n T v /\ q=(P-S i+(P-n))%nat /\ fallsTo P (S i) x (sixLabel P::ws) q n T v /\
 forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top (G6 & Ha & Ng & E & U). cbn [raise] in Top. pose proof (raise_nonneg i (P-1)) as Rn.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 destruct (W _ Rs) as [D Good].
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ D (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Run:forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt (P-1+(P-P)) P s (KR P-3*x+6) l rr).
 { intros l rr. replace (P-1+(P-P))%nat with (P-1)%nat by lia. rewrite <-U,<-E.
   exact (low_descent (P-1) a b G P ltac:(lia) ltac:(replace (S (P-1)) with P by lia;exact Ha) G6 ltac:(rewrite E;lia) l rr). }
 unfold cascadeH. fold s.
 pose proof (seek_stop P s (KR P-3*x+6)) as Stp.
 pose proof (seek_shift (raise (P-1) i) Rn P s (KR P-3*x+6) 0) as Sh.
 rewrite (seek_neg P s _ Ng) in *.
 pose proof (later_runG P h H2 i (P-1) s P s (KR P-3*x+6) (fam_all P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia)) as L.
 pose proof (later_closed i (P-1+(P-P)) P s (KR P-3*x+6) ltac:(lia) Stp) as C.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 replace (s+raise (P-1) i) with (lowStart P x+raise P (S i)) in St2 by (unfold s;cbn [raise];ring).
 replace (P-1-i)%nat with (P-S i)%nat in * by lia.
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[cbn [length];lia|]. split;[constructor;[unfold sixLabel;pose proof (LpN_pos P);lia|exact All]|]. split;[tauto|]. split;[lia|]. split;[lia|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite (raise_scale (P-P) i (P-1)),<-Sh by lia. unfold s. cbn [raise]. do 2 f_equal. ring.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.

Lemma strip_childG P h x j q n T v :
 (2<=h)%nat -> (h+j<P)%nat -> fam P h x -> 8*scale P<=15*(lowStart P x+raise P (S j)) ->
 halted P h (lowStart P x+raise P j) (P-j) n T v -> q=(P-j+(P-n))%nat -> shortEnd q n T v.
Proof.
 intros H2 J W Slope St Q. rewrite (raise_last j P),Z.add_assoc in Slope by lia. subst q.
 exact (short_endG P h _ (P-j) n T v H2 (fam_all P h x _ W (reseed_raise P h x j P _ ltac:(lia) (reseed_start P h x))) ltac:(lia) St Slope).
Qed.
Theorem visitBG P h x a b e j :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> fam P h x -> lin3xt9_core.ddSlot P x e a b -> onStrip P j x ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b (sixGap P-e) P) ws q n T v.
Proof.
 intros Rg H2 J W [E0 C] [Top Slope]. pose proof (raise_nonneg j P) as Rn.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 pose proof (cascade_runG P h x j a b (sixGap P-e) H2 W J Top E U B I (proj1 (proj2 C))) as R.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_childG P h x j q n T v H2 J W Slope St Q) as (i & m & Cost & End).
 exists i,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.
Theorem visitHG P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> fam P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v.
Proof.
 intros H2 J W Slot [Top Slope].
 pose proof (cascadeH_runG P h x i a b G H2 W J Top Slot) as R.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_childG P h x (S i) q n T v H2 J W Slope St Q) as (i0 & m & Cost & End).
 exists i0,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.

End Cast.
(* The other end, past the limit 512 X: the register falls as a whole train of its own size (lin3xu2_core.fellAll). *)
Theorem placeH P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> windowed P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\
 (fellAll q T -> forall l Bs g R,ge2 Bs ->
  pos (P-1) a b G P (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
  Walk l (Z.to_N v::leftOf ws++Bs) (N.of_nat (6*Lp q+2)) (placeTape q n T g R)).
Proof.
 intros H2 J W Slot Hi.
 assert (Top:15*(lowStart P x+raise P (S i))<8*scale P).
 { pose proof (raise_closed (S i) P ltac:(lia)) as A. pose proof (scale_pos (S P-S i)). rewrite scaleS in A. unfold lowStart. lia. }
 pose proof (cascadeH_runG good res_good P h x i a b G H2 (fam_windowed _ _ _ W) J Top Slot) as R.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct F as (_ & All & V6 & Hn & Sum & N0 & _). intros Fell l Bs g R HB.
 assert (HB2:ge2 (leftOf ws++Bs)).
 { apply Forall_app. split;[|exact HB]. unfold leftOf. apply Forall_rev,Forall_map. inversion All;subst.
   match goal with X:Forall _ ws |- _ => revert X end. apply Forall_impl. intros z Hz. lia. }
 eapply evstep_progress_trans;[apply Run|]. rewrite <-ls_app3,<-btoks_app.
 exact (place_end P q n T v l _ g R ltac:(lia) ltac:(lia) N0 Fell V6 HB2).
Qed.
End lin3xu9_cast.

Module lin3xu9_mark.
(* The sizes of the dropped markers and of the last state, over any residue (the parameter of lin3xu9_cast).
   edge n T   : no marker absorbed yet, or the value is within one step below zero.
   drop_size  : before a further drop the register is at most of the size it started with.
   later_marks: every dropped marker lies in [6 LpN (r-j) + 2, 6 LpN p + 2 + 3 4^p] (the first one as given).
   last_small : at a short end 0 < -T <= 8 4^p and at least (p-3)/2 markers are left.  Register only. *)
Import lin3e17_law lin3xu2_fall lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_abs lin3e17_val lin3d27_death lin3e38_sz lin3e774_residue
 lin3e775_clock lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition edge p n T := (n=p \/ -2*scale (S n)<=T) /\ T mod 4=0.
Lemma scale_mod n : (1<=n)%nat -> scale n mod 4=0.
Proof. intro H. destruct n as [|n];[lia|]. rewrite scaleS,Z.mul_comm. apply Z.mod_mul. lia. Qed.
Lemma mod4_add a b : a mod 4=0 -> b mod 4=0 -> (a+2*b) mod 4=0.
Proof. intros A B. rewrite Z.add_mod,Z.mul_mod,A,B by lia. reflexivity. Qed.
Lemma scale_mono a b : (a<=b)%nat -> scale a<=scale b.
Proof. intro H. unfold scale. apply Z.pow_le_mono_r;lia. Qed.
Lemma seek_edge n : forall T v,T mod 4=0 -> let '(u,Y,_):=seek n T v in (u=n /\ Y=T \/ -2*scale (S u)<=Y) /\ ((1<=u)%nat -> Y mod 4=0).
Proof.
 induction n as [|n IH];intros T v M;cbn [seek];[split;[left;split;reflexivity|intros _;exact M]|].
 destruct (Z.ltb_spec T 0) as [N|A];[split;[left;split;reflexivity|intros _;exact M]|].
 destruct n as [|n].
 - cbn [seek]. split;[right;rewrite scaleS;change (scale 0) with 1;lia|lia].
 - assert (M1:(4*T-2*scale (S (S n))) mod 4=0) by (rewrite scaleS;replace (4*T-2*(4*scale (S n))) with ((T-2*scale (S n))*4) by ring;apply Z.mod_mul;lia).
   specialize (IH (4*T-2*scale (S (S n))) (v+3*T) M1).
   destruct (seek (S n) (4*T-2*scale (S (S n))) (v+3*T)) as [[u Y] w]. destruct IH as [[(E & F)|B] C].
   + split;[right;subst;lia|exact C].
   + exact (conj (or_intror B) C).
Qed.
(* The size of the register after a search. *)
Lemma seek_sizeU n : forall T v, 15*T<8*scale n -> T mod 4=0 ->
 let '(u,Y,w):=seek n T v in ((1<=u)%nat -> Y mod 4=0) /\ v<=w<=v+3*scale n.
Proof.
 induction n as [|n IH];intros T v C M.
 - cbn [seek]. split;[lia|]. pose proof (scale_pos 0). lia.
 - cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
   + split;[intros _;exact M|]. pose proof (scale_pos (S n)). lia.
   + rewrite (scaleS n) in C |- *.
     specialize (IH (4*T-2*(4*scale n)) (v+3*T) ltac:(lia)
       ltac:(replace (4*T-2*(4*scale n)) with ((T-2*scale n)*4) by ring;apply Z.mod_mul;lia)).
     destruct (seek n (4*T-2*(4*scale n)) (v+3*T)) as [[u Y] w]. destruct IH as (I1 & I2). split;[exact I1|]. lia.
Qed.
Lemma drop_size p h s r n T v : (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 15*(s+2*scale (S r))<8*scale p -> (r+(p-n)<=p)%nat.
Proof.
 intros R0 H [[E|E] _] Top;[lia|]. unfold halted in H. destruct H as (L & [_ Tr] & N0 & _).
 destruct (Nat.le_gt_cases (r+(p-n)) p) as [Ok|Bad];[exact Ok|exfalso].
 destruct (Nat.le_gt_cases (r+(p-n)) n) as [B|B];[lia|].
 pose proof (scale_pos (p-n)) as St.
 assert (U:scale (p-n)*scale (S r)=scale (S (r+(p-n)))) by (rewrite <-scale_add;f_equal;lia).
 pose proof (scale_mono (S (S n)) (S (r+(p-n))) ltac:(lia)) as V. rewrite (scaleS (S n)) in V. rewrite (scaleS n) in E,V. pose proof (scale_pos n).
 assert (F:15*T-8*scale n<= -30*scale (S (r+(p-n)))).
 { rewrite Tr,<-U. replace (-30*(scale (p-n)*scale (S r))) with (scale (p-n)*(-30*scale (S r))) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 lia.
Qed.
Lemma label_mono a b : (a<=b)%nat -> 6*Z.of_N (LpN a)+2<=6*Z.of_N (LpN b)+2.
Proof. intro H. pose proof (LpN_Z a) as A. pose proof (LpN_Z b) as B. fold (scale (S a)) in A. fold (scale (S b)) in B. pose proof (scale_mono (S a) (S b) ltac:(lia)). lia. Qed.
Section Marks.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Lemma later_marks p h lo hi : (2<=h)%nat -> 6*Z.of_N (LpN p)+2+3*scale p<=hi -> forall j r s n T v,
 famAt Rq p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> 15*(s+raise r j)<8*scale p -> edge p n T ->
 lo<=6*Z.of_N (LpN (r-j))+2 -> lo<=v<=hi ->
 let '(ws,(q,u,Y,w)):=later j (r+(p-n)) n T v in
 Forall (fun m=>lo<=m<=hi) ws /\ lo<=w<=hi /\ edge p u Y.
Proof.
 intros H2 Hi. induction j as [|j IH];intros r s n T v Sd R0 St Top Ed Lo V;cbn [later].
 - exact (conj (Forall_nil _) (conj V Ed)).
 - cbn [raise] in Top. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (drop_size p h s r n T v ltac:(lia) St Ed ltac:(lia)) as Q.
   pose proof (next_dropG Rq HR p h s r n T v (fun c=>Sd c r ltac:(lia)) ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   destruct Ed as [Ed M4]. pose proof (scale_mod (S q) ltac:((clear - q; lia))) as Ms.
   assert (M1:(T+2*scale (S q)) mod 4=0) by (apply mod4_add;assumption).
   pose proof (seek_edge n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) M1) as Se.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   assert (Slope:15*(T+2*scale (S q))<8*scale n).
   { destruct St as (Ln & Tr & _). destruct (Z_lt_le_dec (15*(T+2*scale (S q))) (8*scale n)) as [A|A];[exact A|exfalso].
     assert (U:scale (p-n)*(2*scale (S r))=2*scale (S q)) by (rewrite Z.mul_assoc,(Z.mul_comm _ 2),<-Z.mul_assoc,<-scale_add;do 2 f_equal;unfold q;clear;lia).
     rewrite <-U in A. apply (track_slope _ _ _ _ _ _ Tr) in A. lia. }
   pose proof (seek_sizeU n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) Slope M1) as Sz.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 _]. destruct Sz as [_ Sz]. destruct Se as [Se Sm].
   assert (Un:(h<u0<=p)%nat) by (unfold halted in St1;tauto).
   assert (Ln:(n<=p)%nat) by (unfold halted in St;tauto).
   assert (Ed1:edge p u0 Y0).
   { split;[|apply Sm;(clear - H2 Q R0 Un q; lia)]. destruct Se as [(E1 & E2)|B];[|right;exact B].
     destruct Ed as [E|E];[left;(clear - E E1 H2 R0 Un; lia)|right]. subst u0 Y0. pose proof (scale_pos (S q)). lia. }
   pose proof (label_mono q p Q) as L1. pose proof (label_mono (r-S j) q ltac:(unfold q;(clear - H2 R0 Un; lia))) as L2. pose proof (scale_mono n p Ln) as S1.
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (famAt_up Rq p h s r Sd ltac:((clear - H2 Q R0 Un q; lia))) ltac:((clear - H2 Q R0 Un q; lia)) St1 ltac:(lia) Ed1
     ltac:(replace (r-1-j)%nat with (r-S j)%nat by (clear - H2 Q R0 Un q; lia);exact Lo) ltac:((clear - H2 Hi L1 L2 Lo Q R0 S1 Sz Un q; lia))).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;(clear - H2 Le Ln Q R0 Un q; lia)).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]]. destruct IH as (A & B & C).
   split;[constructor;[exact V|exact A]|]. exact (conj B C).
Qed.
End Marks.
Lemma last_small p h s r n T v : (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 8*scale p<=15*(s+2*scale (S r)) ->
 -T<=8*scale p /\ (p<=2*n+3)%nat.
Proof.
 intros R0 H [Ed _] Sl. unfold halted in H. destruct H as (L & Tr & N0 & _). pose proof (scale_mono n p (proj2 L)) as Mn.
 pose proof (scale_mono r p R0) as Mr. pose proof (scale_pos n) as N1. rewrite scaleS in Sl.
 destruct (Nat.eq_dec n p) as [E|E].
 - subst n. destruct Tr as [[_ [_ A]] _]. replace (p-p)%nat with O in A by lia. change (T=s) in A. split;lia.
 - destruct Ed as [Ed|Ed];[lia|]. rewrite scaleS in Ed. split;[lia|].
   pose proof (track_below _ _ _ _ _ Tr) as Bl. destruct Tr as [_ Tr]. pose proof (scale_pos (p-n)) as St.
   assert (F:scale (p-n)*1<=scale (p-n)*(8*scale p-15*s)) by (apply Z.mul_le_mono_nonneg_l;lia).
   replace (scale (p-n)*(8*scale p-15*s)) with (-(scale (p-n)*(15*s-8*scale p))) in F by ring. rewrite <-Tr in F.
   destruct (Nat.le_gt_cases (p-n) (n+3)) as [Ok|Bad];[lia|exfalso].
   pose proof (scale_mono (4+n) (p-n) ltac:(lia)) as V. rewrite scale_add in V. change (scale 4) with 256 in V. lia.
Qed.
End lin3xu9_mark.

Module lin3xh4_merge.
(* Numbers of the short merge at the contact of pair two, 352 < c <= 412: the sizes and residues of the shorter child and of its token. *)
(* Numbers of the shorter child after n of the p levels are left, q + n = 2p. *)
Import lin3r_rules lin3b1_jump lin3s7_blk lin3e9_unit lin3e774_residue lin3e35_wok lin3e775_bill lin3e775_walk lin3e17_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Lemma scale_sum p q n : (q+n=2*p)%nat -> (1<=p)%nat ->
 scale q*scale n=scale p*scale p /\ 16*scale (q+n-2)=scale p*scale p.
Proof.
 intros J P1. rewrite <-!scale_add. split;[f_equal;lia|].
 replace (p+p)%nat with (S (S (q+n-2))) by lia. rewrite !scaleS. ring.
Qed.
Lemma even_value p q n T : (q+n=2*p)%nat -> (1<=p)%nat ->
 15*shortE q n T= -(480*(scale n*T))+256*(scale n*scale n)-76.
Proof.
 intros J P1. destruct (scale_sum p q n J P1) as (E1 & E2).
 unfold shortE,evenValue,afterValue. change (hdd true) with O.
 pose proof (cK_closed n) as EcK. pose proof (LpN_Z n) as EL.
 fold (scale (S n)) in EL,EcK.
 assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
 { unfold scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia.
   replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia.
   rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
 rewrite E3 in EcK. rewrite (scaleS n) in EcK,EL. rewrite (scaleS q).
 assert (E4:scale n*(3*Z.of_N (LpN n))=scale n*(4*scale n-1)) by (rewrite EL;reflexivity).
 replace (scale n*(T+4*scale q+6*Z.of_N (LpN n)-6)) with (scale n*T+4*(scale q*scale n)+2*(scale n*(3*Z.of_N (LpN n)))-6*scale n) by ring.
 rewrite E1,E4. revert E2 EcK.
 generalize (cK n) (scale (q+n-2)) (scale p*scale p). intros c s x E2 EcK.
 replace (scale n*(4*scale n-1)) with (4*(scale n*scale n)-scale n) by ring. lia.
Qed.
Lemma even_mod q n T : shortE q n T mod 4=0.
Proof.
 unfold shortE,evenValue. change (hdd true) with O.
 set (s:=scale (q+n-2)). set (v:=afterValue n (T+scale (S q))).
 replace (2048*s*(Z.of_nat 0+1)+12-32*v) with ((512*s+3-8*v)*4) by lia. apply Z.mod_mul. lia.
Qed.
Lemma token_mod p q n T : (q+n=2*p)%nat -> (1<=n)%nat -> T mod 4=0 -> shortToken q n T mod 4=2.
Proof.
 intros J N1 HT. unfold shortToken. destruct (lin3v04_res.qK_res (n-1)) as [c ->].
 pose proof (Z.div_mod T 4 ltac:(lia)) as DT. rewrite HT in DT.
 pose proof (Z.div_mod (shortE q n T) 4 ltac:(lia)) as DE. rewrite even_mod in DE.
 replace (shortE q n T+(4*c+2*Z.of_nat (n-1))-T-2*Z.of_nat q+10+2*Z.of_nat (q+n+3))
  with (2+(shortE q n T/4+c+Z.of_nat n-T/4+3)*4) by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
End lin3xh4_merge.

Module lin3xu9_price.
(* What stands behind the cascade, for any register size and any number j of drops.
   cost_sum   : the bill of the shorter child plus the room its frozen word needs is E + 8 L + 8: a multiple of 4 whatever the word's size is (the digit sums cancel).
   gap_range  : the gap in front of the word is that of the undropped price (lin3xu2_core.token_strip) and lies in the walk's range.
   marker_trail: the markers of the walk (lin3ya5_price.drop_walk) read as a trail (first one = the head). *)
Import lin3e17_law lin3xu2_fall lin3xu2_core lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e20_zone
 lin3e35_cst lin3e38_sz lin3e774_residue lin3e775_bill lin3e775_walk lin3xu9_mark lin3e223_place lin3e35_kap.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation p4_eq := lin3e93_sweep.p4_eq.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bnE := lin3v07_zero.bnE.
Lemma cells_two p : (2<=p)%nat -> Z.of_nat (lin3e51_wakef.fzcl p)=11+6*Z.of_nat p+Z.of_N (kapG 2 p) /\ Z.of_N (kapG 1 (S p))=1+Z.of_N (kapG 2 p) /\ 0<=Z.of_N (kapG 2 p)<=3*Z.of_nat p.
Proof.
 intro H. pose proof (LpN_ge5 p ltac:(lia)) as L5.
 split;[|split].
 - rewrite lin3e51_wakef.fzcl_eq. pose proof (lin3e98_real.fz_cells p ltac:(pose proof (LpN_eq p);lia)) as F. lia.
 - pose proof (kapG_split p 1 1 ltac:(lia) ltac:(lia)) as K. change (1+p)%nat with (S p) in K. change (cellsW (blkN p (LpN p-(1+N.of_nat 1))))%N with (kapG 2 p) in K. lia.
 - pose proof (kapG_le 2 p). lia.
Qed.
Lemma cost_sum q n T : let p:=(q+n+2)%nat in (1<=q+n)%nat ->
 (N.of_nat (lin3e51_wakef.fzcl p)<=?8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N=true /\
 shortE q n T<=shortCost q n T<=shortE q n T+5*Z.of_nat p+7 /\
 shortCost q n T+Z.of_N (bneedG p)=shortE q n T+8*Z.of_N (LpN (p-1))+8 /\
 shortCost q n T+Z.of_N (bnE p)=shortE q n T+8*Z.of_N (LpN p)+8.
Proof.
 intros p H. destruct (cells_two p ltac:(unfold p;lia)) as (F & K1 & K2).
 pose proof (LpN_lin (p-1)) as L1.
 assert (C:(N.of_nat (lin3e51_wakef.fzcl p)<=8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 assert (S0:shortCost q n T=shortE q n T+2*Z.of_nat p+7+Z.of_N (kapG 2 p)).
 { unfold shortCost. cbv zeta. replace (q+n+3)%nat with (S p) by (unfold p;lia). rewrite psiE_gen. pose proof (cOv_gen p). lia. }
 split;[apply N.leb_le;exact C|]. split;[lia|]. split.
 - rewrite S0. unfold bneedG. rewrite lin3e0_fastphi.LpF_eq in *. lia.
 - rewrite S0. unfold bnE. pose proof (lin3e98_frz0.frz_room0 p) as Fr. rewrite <-lin3e51_wakef.fzcl_eq in Fr. rewrite LpN_eq in *. lia.
Qed.
Lemma cost_pos q n T i m : bill q n T true (T+scale (S q)) i m -> 0<=shortCost q n T.
Proof.
 intros (I & C & F). set (P:=(q+n+3)%nat) in *. fold (shortE q n T) in C,F.
 pose proof (lin3r19_jump.used_psi (FE P tE) i i (or_introl eq_refl) ltac:(change (maxSN (FE P tE)) with (LpN P-1)%N;lia) ltac:(lia)) as U. rewrite N.sub_diag in U.
 assert (E:shortCost q n T=Z.of_N (usedFN (FE P tE) i i)+Z.of_nat (cOv P)) by (unfold shortCost;fold P;lia). lia.
Qed.
Lemma scale_p4 n : p4 n=scale n. Proof. exact (p4_eq n). Qed.
Lemma tk_numbers X a p0 Y XX aa aT Pz qz T E qk tk :
 1000000<=X -> 0<=Pz<=X -> 1000000*X<=XX -> 4096*XX<=Y -> 0<a<=X -> 1<=p0<=a -> a<=aa<=XX -> a<= -aT -> -aT<=8*XX -> T<= -1 -> -T<=8*X ->
 15*E= -(480*aT)+256*aa-76 -> 0<=qk<=8*X -> tk=E+qk-T-2*qz+10+2*(2*Pz+3) -> 0<=qz<=2*Pz ->
 p0+2<=tk<=64*Y+2.
Proof. intros. split;lia. Qed.
Theorem gap_range ka j q n T : let P:=PK ka in let tk:=shortToken q n T in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 ->
 4096*(scale P*scale P)<=p4 (upperP ka) -> Z.of_nat P<=scale P -> 1000000<=scale P ->
 p4 (P0K ka)+2<=tk<=64*p4 (upperP ka)+2 /\ tk mod 4=2.
Proof.
 intros P tk J Q N Nl T0 T8 Tm Up PX XB. set (X:=scale P) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 unfold tk. rewrite Q,(token_strip P n T j ltac:(clear - N P;lia) J ltac:(clear - N P Pe;lia)). set (q1:=(P+(P-n))%nat).
 assert (J1:(q1+n=2*P)%nat) by (unfold q1;lia).
 pose proof (lin3xh4_merge.even_value P q1 n T J1 ltac:(clear - N;lia)) as EV.
 pose proof (lin3xh4_merge.token_mod P q1 n T J1 ltac:(lia) Tm) as Tk. split;[|exact Tk].
 pose proof (scale_pos n) as N0. pose proof (scale_mono n P ltac:(clear - N P;lia)) as Nx. fold X in Nx.
 pose proof (qK_closed (n-1)) as Eq. replace (S (S (n-1))) with (S n) in Eq by (clear - J1 N P Pe q1;lia). fold (scale (S n)) in Eq. rewrite scaleS in Eq.
 pose proof (scale_mono (P0K ka) n ltac:(lia)) as P0n. rewrite <-scale_p4 in P0n. pose proof (scale_pos (P0K ka)) as P1. rewrite <-scale_p4 in P1.
 assert (AA:scale n<=scale n*scale n<=X*X) by (split;[rewrite <-(Z.mul_1_r (scale n)) at 1;apply Z.mul_le_mono_nonneg_l;(clear - N0;lia)|apply Z.mul_le_mono_nonneg;(clear - N0 Nx X;lia)]).
 assert (AT:scale n<= -(scale n*T)) by (rewrite <-Z.mul_opp_r;rewrite <-(Z.mul_1_r (scale n)) at 1;apply Z.mul_le_mono_nonneg_l;clear - N0 T0;lia).
 assert (AU: -(scale n*T)<=8*(X*X)) by (rewrite <-Z.mul_opp_r;replace (8*(X*X)) with (X*(8*X)) by ring;apply Z.mul_le_mono_nonneg;(clear - N0 Nx T0 T8 X;lia)).
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;(clear - X XB;lia)).
 assert (P01:1<=p4 (P0K ka)<=scale n) by (split;[lia|exact P0n]).
 refine (tk_numbers X (scale n) (p4 (P0K ka)) (p4 (upperP ka)) (X*X) (scale n*scale n) (scale n*T) (Z.of_nat P) (Z.of_nat q1) T (shortE q1 n T) (Z.of_N (qK (n-1))) _
   XB (conj (Nat2Z.is_nonneg P) PX) XX Up (conj N0 Nx) P01 AA AT AU T0 T8 EV _ _ _).
 - clear -Eq Nx N0. lia.
 - unfold shortToken. clear -J1. lia.
 - clear -J1. lia.
Qed.
Theorem marker_trail ka lo ws v g Rt : 6<=v -> Forall (fun m=>6<=m) ws ->
 (Forall (fun m=>lo+2<=m<=64*p4 (PK ka)) (ws++[v])) -> p4 (P0K ka)<=lo ->
 exists hd vs,(hd=Z.to_N (List.hd v ws-2)) /\ length vs=length ws /\ Forall (lin3e707_token.broad ka) (hd::vs) /\
 lin3e9_ret.gapsR (Z.to_N v::leftOf ws) ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf.
Proof.
 intros V6 W6 B Lo.
 assert (E:exists X0 Xs,ws++[v]=X0::Xs /\ X0=List.hd v ws /\ length Xs=length ws).
 { destruct ws as [|x ws];[exists v,(@nil Z);split;[reflexivity|];split;reflexivity|]. exists x,(ws++[v]). split;[reflexivity|]. split;[reflexivity|]. rewrite length_app. cbn [length]. lia. }
 destruct E as (X0 & Xs & E & H0 & Ln).
 assert (B6:Forall (fun m=>6<=m) (ws++[v])) by (apply Forall_app;split;[exact W6|constructor;[exact V6|constructor]]).
 rewrite E in B,B6.
 exists (Z.to_N (X0-2)),(map (fun x=>Z.to_N (x-2)) Xs). split;[rewrite H0;reflexivity|]. split;[rewrite length_map;exact Ln|]. split.
 { change (Z.to_N (X0-2)::map (fun x=>Z.to_N (x-2)) Xs) with (map (fun x=>Z.to_N (x-2)) (X0::Xs)). apply Forall_map.
   revert B B6. generalize (X0::Xs). intros L B B6. rewrite Forall_forall in *. intros x I. specialize (B x I). specialize (B6 x I). cbv beta in *.
   unfold lin3e707_token.broad. rewrite Z2N.id by lia. lia. }
 assert (Er:Z.to_N v::leftOf ws=rev (map Z.to_N (X0::Xs))) by (rewrite <-E,map_app,rev_app_distr;reflexivity).
 assert (Em:map (fun x=>(Z.to_N x-2)%N) Xs=map (fun x=>Z.to_N (x-2)) Xs).
 { inversion B6 as [|? ? _ B7];subst. apply map_ext_in. intros x I. rewrite Forall_forall in B7. specialize (B7 x I). cbv beta in B7. lia. }
 rewrite Er. cbn [map]. rewrite lin3e9_ret.gapsR_trail,trailRuns_den,trailR_app,trailR_one,map_map,Em.
 replace (Z.to_N X0-2)%N with (Z.to_N (X0-2)) by lia. reflexivity.
Qed.
End lin3xu9_price.

Module lin3xw8_pick.
Import lin3b1_jump lin3v07_zero.
Local Open Scope Z_scope.
Definition needR P : Z := Z.of_N (bnE (2*P+2)).
Lemma lp_mono a b : (a<=b)%nat -> Z.of_N (LpN a)<=Z.of_N (LpN b).
Proof. intro H. pose proof (lin3xu9_mark.label_mono a b H). lia. Qed.
End lin3xw8_pick.

Module lin3e774_walk.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e11_inv lin3e20_zone lin3e27_merge lin3e34_tr lin3e41_tow lin3e525_tick
 lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e665_align lin3e672_lean lin3e695_turn lin3e767_cross lin3e767_walk
 lin3e774_inside lin3e40_cross.
Local Open Scope Z_scope.
Local Opaque KR rowIn.
Theorem train_walk d r u z g R :
 let P:=dP d in let rl:=rowPrice d r u in let h:=(u/2)%nat in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d rl -> (4100<=g)%N -> MRof P rl<=Z.of_N g-4 ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,None)] R
  [(passGaps d r (S u) h++fst (fst (spentSlot P rl g)),None,snd (spentSlot P rl g))] R.
Proof.
 intros P rl h V Long Dig Pres Band Hg Hroom X G. intros s n Hs EX EG.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz.
 assert (Er:(Z.of_N G-Z.of_N (bOf (S P) s))%Z=rowIn d r u) by (rewrite EG;fold P;ring).
 destruct (to_slot d r u z s n G V Long (proj1 (train_limits _ _ Sz Band)) Pres Hs Er)
   as (Bs & a & b & Path & EBl & Due).
 destruct (train_merge d rl _ _ _ _ _ a b D Sz Band (Dig u h (le_n _) (le_n _)) Path Due)
   as (s1 & n1 & Rem & rhoE & nE & HX & EM & OG & PEv).
 set (ys:=map (valueAt d r u) (seq 0 h)).
 assert (Lbl:map Z.of_N (rev Bs)=X::map (fun x=>KR P+6-3*x) ys).
 { unfold ys. rewrite EBl. unfold labels. rewrite EX,map_map. reflexivity. }
 replace (PEof (dP d)) with (2*S P+2)%nat in PEv by (unfold PEof,P;lia).
 pose proof (row_merge P (KR P) s n G X rl ys _ g [] _ _ _ _ _ _
    ltac:(pose proof (proj1 D);unfold P;lia) HX EM Hg Hroom OG PEv Lbl) as Run.
 unfold spentSlot,MRof.
 replace (Z.of_N g-4-(128*4^Z.of_nat P*rl+PEc (S P) (KR P) true-psi (FE (2*S P+2) tE) 0+Z.of_nat (cOv (2*S P+2))))
   with (Z.of_N g-4-(128*4^Z.of_nat P*rl+PEc (S P) (KR P) true-psi (FE (2*S P+2) tE) 0)-Z.of_nat (cOv (2*S P+2))) by ring.
 intros l. unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged.
 replace (S u-1)%nat with u by lia. exact (Run R l).
Qed.
End lin3e774_walk.

Module lin3xd9_head.
(* the closing token that drops to the word q = P-1 in front of a whole train P, reaches the first marker (0 <= Y) and
   switches there (2Y < 4^P): it runs through the whole train.  x is the token at scale P, Y = 33*4^P - chargeAt P x. *)
Import lin3r_rules lin3e35_kap lin3e35_wok.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma scaleP ka : (3<=ka)%nat -> exists q,PK ka=S q /\ (2<=hK ka<q)%nat /\ (3*hK ka+4<=PK ka)%nat /\ (100<=q)%nat.
Proof.
 intro K. pose proof (h_bd ka K) as Hh. pose proof (P_l ka K) as PL. unfold lK in PL.
 pose proof (LpN_lin (ka-1)) as Hl. exists (PK ka-1)%nat. lia.
Qed.
End lin3xd9_head.
