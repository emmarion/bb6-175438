(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi
 d40_to_r20_jumpc e103_to_xv8_ftr e110_to_h08_path e12_to_e17_bval e17_to_e19_step e17_to_f74_low e184_to_e227_upper e185_to_e650_third
 e197_to_e213_contact e221_to_e613_wide e224_to_e483_uniform e229_to_e233_mark e229_to_e549_four e22_aend_to_aend e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e35_to_e702_cancel e38_to_e579_speed e38_to_e772_index e39_to_w08_pow
 e409_to_h50_bridge e40_to_e108_tow e426_to_f44_endv e437_to_e566_core e445_to_i49_final e491_to_e706_join e503_to_e538_tests e522_to_e566_weight
 e544_to_h24_row e547_to_h17_limit e549_to_i12_two e558_to_h89_step e565_to_exv_law e569_to_e597_land e586_to_e762_edge e629_to_e636_short
 e630_to_e674_lift e674_to_i47_put e678_to_e716_rear e774_to_xu8_good m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e732_parent.
Import lin3e41_tow lin3e570_row lin3e570_slots lin3e635_stream lin3e551_read lin3e569_track lin3e675_close lin3e34_tr lin3e20_zone lin3e729_quiet
 lin3e729_slots lin3e323_base lin3e716_rear.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill sentAt keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue lin3e584_plan.amount lin3e437_six.secondD lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e636_base.clockState
 lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY rowPrice
 lin3e550_first.firstPrice rowIn lin3e664_head.pays lin3e666_tail.flexible lin3e584_row.profile rowFund lin3e674_clock.walkingVisits
 lin3e729_caller.returnFields lin3e716_iter.rearAfter lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma clock_keep d r u z R :
 present d r u z ->
 kept d r u (u/2) R z
   (slotRuns (dP d) (visible z) (runsZ (Pnx (dP d)) (tl z) R)).
Proof.
 intro P. pose proof (proj1 (whole_prefix _ _ _ _ R P)) as I.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 P)) as (G & a & b & t & Eq & F).
 subst z. rewrite visible_row. split;[exact I|].
 cbn [slotRuns runsZ lvOf tl]. rewrite split_trail. reflexivity.
Qed.
End lin3e732_parent.

Module lin3e767_cross.
Import Individual62 lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_asc lin3e35_kap lin3e38_sz lin3e40_cross lin3e41_tow lin3e525_tick
 lin3e570_row lin3e573_order lin3e594_prefix lin3e664_solid lin3e664_prefix lin3e665_align lin3e766_place lin3e767_stock lin3e732_parent.
Local Open Scope nat_scope.
Local Opaque KR AP rowIn.
Definition labels d r u s n :=
 Z.of_N (6+3*s+n)::List.map (fun i=>KR (dP d)+6-3*valueAt d r u i)%Z (seq 0 (u/2)).
Definition contactData P x G a b :=
 (a<=2*LpN (S P))%N /\ (6<=G)%N /\
 (Z.of_N (bOf (S P) a)+(6*Z.of_N (LpN P)-4-Z.of_N G)=KR P-4*x)%Z /\
 (3*Z.of_N a+Z.of_N b=KR P-3*x)%Z.
Lemma ample P : RegSz P -> (4096<=sixGap P)%N.
Proof.
 intros [H _]. unfold sixGap. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_lin P). lia.
Qed.
Theorem to_slot d r u z s n Y :
 let P:=dP d in let h:=u/2 in let G:=(sixGap P-ue (dcl d))%N in
 viable d r -> durable d r u -> (rowPrice d r u<=AP P)%Z ->
 present d r u z -> (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z ->
 exists Bs a b,Crosses P s n Y (passGaps d r u h++[sixGap P]) Bs a b G /\
 List.map Z.of_N (rev Bs)=labels d r u s n /\ contactData P (rowPrice d r u) G a b.
Proof.
 intros P h G V Long Price Pres S0 E.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz. fold P in Sz.
 assert (H:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (proj1 (clock_keep d r u z [] Pres)) as Old.
 pose proof (ample P Sz) as Min.
 pose proof (slot_pass d r u h _ D Old H (all_steps _ _ _ V Long Price) Min) as Cross.
 rewrite <-E in Cross.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (K:1<=P) by (pose proof (proj1 Sz);lia).
 destruct (crossU_last _ P _ _ s n Y Ok Step ltac:(lia) K S0 Cross)
   as (Bs & a & b & HX & Ha & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite E in ERe,EU,EBl.
 destruct (solid_record _ _ _ _ D Old H) as [L T]. fold P h in L,T.
 rewrite L in ERe,EU. rewrite T,map_map,<- (KR_KU P K) in EBl.
 exists Bs,a,b. split;[exact HX|]. split;[exact EBl|].
 split;[exact Ha|]. split;[unfold G;lia|]. split;[|exact EU].
 change (Z.of_N G-Z.of_N (bOf (S P) a)=gz (sixGap P)+4*rowPrice d r u-KR P)%Z in ERe.
 unfold gz,sixGap in ERe. rewrite lin3e0_fastphi.LpF_eq in ERe. lia.
Qed.
End lin3e767_cross.

Module lin3e767_shift.
Import lin3b1_jump lin3e9_unit lin3e35_kap lin3e35_hcr lin3e38_sz lin3e27_merge lin3e28_merge lin3e41_tow lin3e702_origin.
Local Open Scope Z_scope.
Local Opaque AP KR.
Definition lowOrigin P := 2*4^Z.of_nat (S P)-(KR P+Cw (S P) false)+Z.of_N (6*LpN P-6).
Lemma window_size ent P k h w : mwin ent P k h w=true -> (h<=P)%nat.
Proof.
 unfold mwin. cbv zeta. intro W.
 repeat match goal with H:(_ && _)%bool=true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
 repeat match goal with H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H end. lia.
Qed.
Theorem shifted_window d :
 let P:=dP d in let h:=dh d in
 LvD d ->
 mwin (dent d) P (dk0 d) h (Z.to_N ((lowOrigin P+4*dc d) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros P h (_ & _ & _ & _ & _ & _ & E & W & _). fold P h in E,W.
 pose proof (window_size _ _ _ _ _ W) as U.
 replace (lowOrigin P+4*dc d)
 with (dD0 d+4*dc d+(-4^Z.of_nat (P-h))*4^Z.of_nat (S (S h))).
 - rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact W.
 - rewrite Z.mul_opp_l, <-Z.pow_add_r by lia.
   replace (Z.of_nat (P-h)+Z.of_nat (S (S h))) with (Z.of_nat (S (S P))) by lia.
   unfold lowOrigin. rewrite E,origin_shift. ring.
Qed.
End lin3e767_shift.

Module lin3e767_merge.
Import Individual62 lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick lin3t_round lin3r13_psi
 lin3e17_val lin3e17_valb lin3e27_merge lin3e32_val lin3e702_cancel lin3e767_shift lin3e767_cross.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR AP lin3e570_row.rowIn.
Definition costData P x rho m :=
 (3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true) /\
 (psi (FE (PEof P) tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true).
End lin3e767_merge.

Module lin3e767_walk.
Import lin3e9_unit lin3e27_merge lin3e34_tr.
Local Open Scope Z_scope.
Local Opaque KR.
Definition spentSlot P x g :=
 ([Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true)],@None N,
  Some (Z.to_N (Z.of_N g-4-MRof P x))).
End lin3e767_walk.

Module lin3e772_bounds.
Import lin3b1_jump lin3r13_psi lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_kap lin3e35_hcr lin3e38_sz lin3e772_index.
Local Open Scope Z_scope.
Definition mergeRange P e x :=
 let A:=chargeAt P x in let X:=4^Z.of_nat P in
 15*A<=112*X \/ (edgeAt P e<A /\ 15*A<=352*X).
Lemma below_ceiling P e x : RegSz P -> mergeRange P e x ->
 x<=AP P.
Proof.
 intros R M. unfold mergeRange,chargeAt in M. cbv zeta in M.
 rewrite AP_R by exact R. pose proof (pow4_L P) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (proj1 R). pose proof (LpN_lin P). lia.
Qed.
Lemma low_two P s x e :
 RegSz P -> (e<=100)%N -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 15*chargeAt P x<=352*4^Z.of_nat P -> (2<=s)%N.
Proof.
 intros K Small S0 B H. unfold chargeAt in H.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 rewrite (psiO_R P K),uE_zero,(cQ_R P K),(KR_R P K) in E.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
 pose proof (proj1 K). pose proof (LpN_lin P). unfold psi at 1 in E. lia.
Qed.
Lemma in_range P s x e :
 let hb:=(LpN (S P) <? s)%N in
 let rho:=(if hb then s-LpN (S P)-1 else s-1)%N in
 RegSz P -> (e<=100)%N -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 0<=x -> mergeRange P e x ->
 (1<=rho<LpN (S P))%N /\
 0<=budgetAt P hb x /\ 15*budgetAt P hb x<=112*4^Z.of_nat P.
Proof.
 intros hb rho K Small S0 B Pos C.
 destruct (bank_comparison _ _ _ _ K S0 B) as [Lo Hi].
 pose proof (proj1 K) as Large.
 assert (U:0<4^Z.of_nat P) by (apply Z.pow_pos_nonneg;lia).
 assert (Edge:16*4^Z.of_nat P<edgeAt P e) by (unfold edgeAt;lia).
 unfold mergeRange in C. cbv zeta in C.
 unfold rho,budgetAt,hb. destruct (N.ltb_spec (LpN (S P)) s) as [H|H].
 - assert (A:15*chargeAt P x<=112*4^Z.of_nat P) by (specialize (Hi ltac:(lia));lia).
   assert (J:(LpN (S P)+2<=s)%N).
   { destruct (N.le_gt_cases s (LpN (S P)+1));[specialize (Lo ltac:(lia))|];lia. }
   unfold chargeAt in *. lia.
 - specialize (Lo ltac:(lia)). pose proof (low_two P s x e K Small S0 B ltac:(lia)). lia.
Qed.
End lin3e772_bounds.

Module lin3e772_merge.
Import Individual62 lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick lin3e17_val lin3e17_valb
 lin3e28_merge lin3e32_val lin3e702_cancel lin3e767_shift lin3e767_cross lin3e767_merge lin3e772_res lin3e772_index lin3e772_bounds.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR AP lin3e570_row.rowIn.
Lemma offset_window d hb x :
 let P:=dP d in let h:=dh d in
 LvD d -> x mod mZ h=dc d ->
 mwin (dent d) P (dk0 d) h
  (Z.to_N ((offset P hb (KR P) x) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros P h D Mod.
 assert (A:mwin (dent d) P (dk0 d) h
   (Z.to_N ((offset P hb (KR P) (dc d)) mod 4^Z.of_nat (S (S h))))=true).
 { destruct hb;[|exact (shifted_window d D)].
   destruct D as (_ & _ & _ & _ & _ & _ & E & W & _). rewrite E in W. exact W. }
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 rewrite Mod in B.
 replace (offset P hb (KR P) x)
 with (offset P hb (KR P) (dc d)+(x/mZ h)*4^Z.of_nat (S (S h))).
 - rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact A.
 - rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia. fold (mZ h).
   unfold offset. rewrite B at 2. ring.
Qed.
Lemma index_from_contact d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> contactData P x G a b ->
 Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e.
Proof.
 intros P e G D Sz (_ & _ & B & _).
 pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small. fold e in Small.
 pose proof (ample P Sz) as H. unfold G,sixGap in B. unfold sixGap in H.
 rewrite lin3e0_fastphi.LpF_eq in B,H. lia.
Qed.
Theorem merge_inside d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> x mod mZ (dh d)=dc d -> contactData P x G a b ->
 0<=x -> mergeRange P e x ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros P e G D Sz Mod C Pos Range.
 pose proof (index_from_contact _ _ _ _ D Sz C) as J.
 destruct C as (Ha & Hg & B & U).
 pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small.
 set (hb:=(LpN (S P) <? a)%N).
 destruct (in_range P a x e Sz Small Ha J Pos Range) as (R & L & Floor).
 fold hb in R,L,Floor.
 pose proof (hit_offset P a G (KR P) x R Hg B) as E.
 pose proof (offset_window d hb x D Mod) as W. fold P in W.
 rewrite <- (bank_offset P hb x Sz) in L,Floor.
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { assert (1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);(clear - P;lia)). clear - G Hg L P e hb;lia. }
 destruct (signed_win (dent d) P (dk0 d) (dh d) a b G _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by (clear - G Hg P e hb;lia).
 assert (EM':mergeB (S P) a b G (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;(clear - P;lia)). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 destruct hb;[exact (conj OG PE)|].
 pose proof (proj1 Sz).
 rewrite same_OG in OG by (clear - H P;lia). rewrite same_PE in PE by lia. exact (conj OG PE).
Qed.
End lin3e772_merge.

Module lin3e772_rich.
Import Individual62 lin3e9_unit lin3e9_inv lin3e34_tr lin3e42_fast lin3e227_upper lin3e230_cost lin3e230_tight lin3e288_reserve lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR AP tollL.
Lemma full_paid P x G a :
 RegA P -> rich P G -> 0<=a -> 12*Z.of_nat P+16+4*x<=24*4^Z.of_nat P ->
 MRof P x<=Z.of_N (hold P G a)-4.
Proof.
 intros R H L B.
 pose proof (cost_merge P 0 R ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia)) as M.
 unfold rich in H. rewrite p4_eq in H,M.
 assert (Eq:MRof P x=MRof P 0+128*4^Z.of_nat P*x).
 { unfold MRof. ring. }
 rewrite Eq. unfold hold,gz.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 set (X:=4^Z.of_nat P) in *. nia.
Qed.
End lin3e772_rich.

Module lin3e773_drop.
Import Individual62 lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_asc lin3e38_sz lin3e525_tick lin3t_round lin3e767_cross lin3e772_index
 lin3e35_hcr lin3e16_turn lin3r19_jump lin3e212_edge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR AP lin3e570_row.rowIn.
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
Import Individual62 lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e38_sz lin3e41_tow lin3e17_val lin3e17_valb lin3e32_val
 lin3e702_cancel lin3e767_cross lin3e767_merge lin3e772_res lin3e772_index lin3e35_hcr lin3e772_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR AP lin3e570_row.rowIn.
Definition retryBand P x :=
 let A:=chargeAt P x in let X:=4^Z.of_nat P in
 15*A<=112*X \/ (8*X+3*Z.of_nat P+12<=A /\ 15*A<=352*X).
Definition retryPrice d x := 0<=x /\ retryBand (dP d) x.
Lemma retry_limits d x :
 RegSz (dP d) -> retryPrice d x ->
 x<=AP (dP d) /\ chargeAt (dP d) x<=24*4^Z.of_nat (dP d).
Proof.
 intros R [_ M]. unfold retryBand in M. cbv zeta in M.
 rewrite AP_R by exact R. pose proof (pow4_L (dP d)) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (proj1 R). pose proof (LpN_lin (dP d)). unfold chargeAt in *. lia.
Qed.
Theorem lower_merge d x a b G :
 let P:=dP d in let X:=4^Z.of_nat P in
 LvD d -> RegSz P -> x mod mZ (dh d)=dc d -> contactData P x G a b ->
 (2<=a<=LpN (S P))%N ->
 8*X+4<chargeAt P x -> 15*chargeAt P x<=352*X ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros P X D Sz Mod (Ha & Hg & B & U) J Min Max. unfold X in *.
 set (hb:=(LpN (S P) <? a)%N).
 assert (R:(1<=(if hb then a-LpN (S P)-1 else a-1)<LpN (S P))%N).
 { unfold hb. destruct (N.ltb_spec (LpN (S P)) a);lia. }
 pose proof (hit_offset P a G (KR P) x R Hg B) as E.
 pose proof (offset_window d hb x D Mod) as W. fold P in W.
 assert (Low:hb=false) by (apply N.ltb_ge;exact (proj2 J)).
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { rewrite bank_offset,Low by exact Sz. unfold budgetAt. clear - Min P;lia. }
 assert (Floor:15*offset P hb (KR P) x<=112*4^Z.of_nat P).
 { rewrite bank_offset,Low by exact Sz. unfold budgetAt. lia. }
 destruct (signed_win (dent d) P (dk0 d) (dh d) a b G _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by (clear - Hg P hb;lia).
 assert (EM':mergeB (S P) a b G (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;(clear - P;lia)). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 rewrite Low in OG,PE.
 pose proof (proj1 Sz).
 rewrite same_OG in OG by lia. rewrite same_PE in PE by lia. exact (conj OG PE).
Qed.
End lin3e773_lower.

Module lin3e773_retry.
Import Individual62 lin3b1_jump lin3s7_blk lin3e9_inv lin3e15_ucls lin3e20_asc lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick lin3e17_val
 lin3e17_valb lin3e767_cross lin3e767_merge lin3e772_index lin3e772_bounds lin3e772_merge lin3e773_lower lin3e773_drop.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e9_unit.AP lin3e570_row.rowIn.
Lemma stay P a : usedTo P a a=0%N.
Proof.
 unfold usedTo,usedFN. rewrite N.sub_diag,N.sub_0_r. lia.
Qed.
Theorem retry_at d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> retryPrice d x -> x mod mZ (dh d)=dc d ->
 contactData P x G a b ->
 exists j rho v, (j<=a)%N /\ (j=a \/ j=LpN (S P)) /\ (usedTo P a j+6<=G)%N /\
   mergeB (S P) j (3*(a-j)+b)%N (G-usedTo P a j)%N (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros P e G D Sz [Pos Price] Mod C.
 assert (Now:forall i v,
   mergeB (S P) a b G (dtsN P)=Some (PEof P,i,v) /\ costData P x i v ->
   (a<=a)%N /\ (a=a \/ a=LpN (S P)) /\ (usedTo P a a+6<=G)%N /\
   mergeB (S P) a (3*(a-a)+b)%N (G-usedTo P a a)%N (dtsN P)=Some (PEof P,i,v) /\ costData P x i v).
 { intros i v M. rewrite stay,N.sub_0_r,N.sub_diag,N.mul_0_r,N.add_0_l.
   exact (conj (N.le_refl _) (conj (or_introl eq_refl) (conj (proj1 (proj2 C)) M))). }
 unfold retryBand in Price. cbv zeta in Price. fold P in Price.
 destruct Price as [High|[Large Max]].
 - destruct (merge_inside d x a b D Sz Mod C Pos (or_introl High)) as (i & v & M).
   exists a,i,v. exact (Now _ _ M).
 - pose proof (index_from_contact _ _ _ _ D Sz C) as B. fold e P in B.
   pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small. fold e in Small.
   pose proof (proj1 C) as Ha. fold P in Ha.
   assert (Min:8*4^Z.of_nat P+4<chargeAt P x) by lia.
   destruct (N.le_gt_cases a (LpN (S P))) as [J|J].
   + pose proof (low_two P a x e Sz Small Ha B Max) as H.
     destruct (lower_merge d x a b G D Sz Mod C (conj H J) Min Max) as (i & v & M).
     exists a,i,v. exact (Now _ _ M).
   + set (L:=LpN (S P)).
     pose proof (drop_room P a x e Sz (conj J Ha) B Large) as H. fold L G in H.
     assert (E:(L<=a)%N) by (unfold L;lia).
     pose proof (move_contact _ _ _ _ _ _ C E H) as R.
     assert (I:(2<=L<=LpN (S P))%N).
     { unfold L. rewrite LpN_S. pose proof (LpN_pos P). lia. }
     destruct (lower_merge d x _ _ _ D Sz Mod R I Min Max) as (i & v & M).
     exists L,i,v. exact (conj E (conj (or_intror eq_refl) (conj H M))).
Qed.
Theorem retry_merge d x s n Y gs Bs a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> retryPrice d x -> x mod mZ (dh d)=dc d ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v,
   Crosses P s n Y gs Bs j m H /\
   mergeB (S P) j m H (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros P e G D Sz Price Mod Run C.
 destruct (retry_at d x a b D Sz Price Mod C) as (j & i & v & J & _ & H & M).
 do 3 eexists. exists i,v. split;[|exact M].
 exact (move_cross _ _ _ _ _ _ _ _ _ j Run J (N.le_trans _ _ _ (N.le_add_r _ _) H)).
Qed.
End lin3e773_retry.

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
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_word
 lin3e17_val lin3e17_ddj lin3e22_climb lin3e22_aend lin3e27_merge lin3e774_tail lin3e20_zone lin3e767_cross lin3e767_merge lin3e774_cost.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition merges p s n G i m :=
 (i<LpN (PEof p))%N /\ forall g l rr, (4100<=g)%N ->
 cfgR l (N.to_nat n) (enc (phiO (S p) (N.to_nat s)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (PEof p) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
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
Import lin3e15_ucls lin3e35_kap lin3e41_tow lin3e525_tick lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e27_merge lin3e28_merge lin3e774_residue
 lin3e774_clock lin3e774_switch lin3e774_land lin3e35_hcr lin3e767_cross lin3e767_merge lin3e774_path lin3e772_index lin3e772_merge lin3e38_sz
 lin3e774_merge.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque AP lin3e570_row.rowIn KR.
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
Lemma middle_merge d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> middle P x -> good P (dh d) (startT P x) ->
 contactData P x G a b ->
 exists i m,merges P a b G i m /\ costData P x i m.
Proof.
 intros P e G D R [Lo Hi] Good C.
 pose proof (index_from_contact _ _ _ _ D R C) as J. fold e P in J.
 destruct C as (Ha & Hg & B & U).
 pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small. fold e in Small.
 assert (H:(LpN (S P)+1<a)%N).
 { destruct (N.le_gt_cases a (LpN (S P)+1)) as [A|A];[|exact A].
   pose proof (proj1 (bank_comparison _ _ _ _ R Ha J) A) as F. unfold edgeAt in F.
   pose proof (pow4_L P) as Q. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia.
   pose proof (LpN_lin P). pose proof (proj1 R). unfold scale in Hi. lia. }
 set (r:=(a-LpN (S P)-1)%N).
 assert (I:(1<=r<LpN (S P))%N) by (unfold r;(clear - G H Ha Hg P e;lia)).
 set (w:=blkN (S P) r).
 assert (K:okG w) by (apply blk_okG;exact (proj2 I)).
 assert (L:length w=S P) by apply blkN_length.
 assert (X:idx w=r) by (apply idx_blkN;exact (proj2 I)).
 assert (Y:Ev w=Z.of_N (bOf (S P) a)+Cw (S P) true).
 { assert (T:(LpN (S P) <? a)%N=true) by (apply N.ltb_lt;lia).
   pose proof (entry_Ev (S P) a (Z.of_N (bOf (S P) a)) 0) as F.
   rewrite T in F. specialize (F (proj1 I) (proj2 I) ltac:(lia)). unfold w,r. lia. }
 assert (Z:aim w G=startT P x).
 { unfold aim,startT,scale. pose proof (D0_R P R) as Q.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia. unfold chargeAt. pose proof (LpN_pos P). lia. }
 destruct (proj1 (proj2 (proj2 Good))) as (Hh & Size & Sz & _).
 refine (finish_train P (dh d) a b G x w Hh Size Sz (conj Ha (conj Hg (conj B U))) K L ltac:(clear - G H Hg I P X e r w;lia)
    ltac:(unfold r in *;(clear - G H Hg I P X e w;lia)) Y _).
 assert (C:clock P (startT P x) 0 P (aim w G)).
 { rewrite Z. apply first_clock. unfold startT. lia. }
 exact (run_clock P _ _ Good P 0 (S P) w G C ltac:(clear - P;lia) ltac:(clear - G H Hg Hh P Size e;lia) K L ltac:(clear - G H Hg I P X e r w;lia) Hg
    ltac:(pose proof (proj1 (proj2 Good));pose proof (scale_pos (S P));(clear - G H H0 H1 Hg I P Z e r w;lia))).
Qed.
End lin3e774_inside.

Module lin3e774_fund.
Import lin3e41_tow lin3e42_fast lin3e550_first lin3e570_row lin3e572_step lin3e34_tr lin3e38_lvl lin3e565_seed lin3e570_block lin3e437_six
 lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e572_depth lin3e767_fund lin3e774_inside lin3e772_rich.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e695_turn.firstTest.
Lemma train_room k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 y=S (thirdDate (thirdLength y)) -> trainPrice d (rowPrice d r y) ->
 (MRof (dP d) (rowPrice d r y)<=Z.of_N (slotFee d r y)-4)%Z.
Proof.
 intros d r K X Y H Band.
 refine (full_paid _ _ _ _ (regA_PL k 3 ltac:(lia)) (phase_rich k x y K X Y) _ (proj2 (train_limits d _ (regPL k 3 ltac:(lia)) Band))).
 refine (proj1 (price_bounds d r (thirdDate (thirdLength y)) _)).
 change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (thirdDate (thirdLength y))).
 rewrite (start_regular k x ltac:(lia) X).
 pose proof (proj1 (proj2 Y)).
 exact (proj2 (fund_regular k x y (thirdDate (thirdLength y)) ltac:(lia) X Y ltac:(lia)) ltac:(lia)).
Qed.
End lin3e774_fund.

Module lin3e774_train.
Import lin3e15_ucls lin3e20_asc lin3e41_tow lin3e525_tick lin3e17_val lin3e17_valb lin3e774_residue lin3e20_zone lin3e767_cross lin3e767_merge
 lin3e9_inv lin3e772_index lin3e772_merge lin3e38_sz lin3e774_merge lin3e773_retry lin3e773_lower lin3e774_inside.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.AP lin3e570_row.rowIn lin3e9_unit.KR.
Lemma raw_merge P a b G i m :
 mergeB (S P) a b G (dtsN P)=Some (PEof P,i,m) -> merges P a b G i m.
Proof.
 intro M. split.
 - exact (proj1 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(lia)))).
 - intros g l r H. exact (proj2 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ g l r M H))).
Qed.
Theorem train_merge d x s n Y gs Bs a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> trainPrice d x -> x mod mZ (dh d)=dc d ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v, Crosses P s n Y gs Bs j m H /\
   merges P j m H rho v /\ costData P x rho v.
Proof.
 intros P e G D R [Pos [Max Good]] M Run C. fold P in Max,Good.
 destruct (Z_le_gt_dec (15*chargeAt P x) (112*scale P)) as [Small|Large].
 - destruct (merge_inside d x a b D R M C Pos (or_introl Small)) as (i & v & EM & Cost).
   exists a,b,G,i,v. exact (conj Run (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
 - destruct (Z_lt_ge_dec (chargeAt P x) (8*scale P+3*Z.of_nat P+12)) as [Low|High].
   + assert (U:middle P x) by (unfold middle;lia).
     destruct (middle_merge _ _ _ _ D R U (Good U) C) as (i & v & W).
     exists a,b,G,i,v. exact (conj Run W).
   + assert (B:retryPrice d x) by (split;[exact Pos|right;fold P;unfold scale in *;split;lia]).
     destruct (retry_merge _ _ _ _ _ _ _ _ _ D R B M Run C) as (j & m & H & i & v & W & EM & Cost).
     exists j,m,H,i,v. exact (conj W (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
Qed.
End lin3e774_train.

Module lin3e774_walklaw.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e9_inv lin3e17_ret lin3e20_asc lin3e20_zone lin3e103_asc
 lin3e774_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR lin3e570_row.rowIn.
Lemma train_WR P s n G Gs g Bs s1 n1 Ge PE rhoE nE Rt :
  1<=P -> Crosses P s n G Gs Bs s1 n1 Ge -> merges P s1 n1 Ge rhoE nE ->
  PEof P=PE -> (4100<=g)%N ->
  (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
  AscWR P s n G [(Gs, Some g, None)] Rt (fst (newGs Bs (5 + 3 * rhoE + nE)%N))
       [(snd (newGs Bs (5 + 3 * rhoE + nE)%N), None,
         Some (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N)] Rt.
Proof.
 intros HP (HB & _ & Run) [Hr E] Eq Hg Room l0 _.
 set (g' := (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N).
 exists Bs,(5+3*rhoE+nE)%N,(sRuns (WOv PE) ++ (S0,g')::Rt).
 split.
 - unfold Arr,denZ. cbn [runsZ btoks ls flat_map runsB]. rewrite trailRuns_den,denA_some by exact HP.
   eapply evstep_progress_trans;[apply Run|].
   pose proof (E g (ls l0 (btoks Bs)) (den Rt 0inf) Hg) as R1.
   rewrite Eq in R1,Hr.
    pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF in R1. cbn [phiF fst] in R1.
    pose proof (usedFN_eq (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE)) as EU. rewrite N2Nat.id in EU.
    assert (Hr' : N.to_nat rhoE < Lp PE) by (rewrite LpN_eq in Hr; lia).
    pose proof (bc_ovf_x PE (N.to_nat rhoE) l0 (btoks Bs) (N.to_nat nE) (N.to_nat g') (den Rt 0inf) Hr') as R2.
    replace (usedF (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE) + cOv PE + N.to_nat g') with (N.to_nat (g - 4)) in R2
      by (unfold g'; lia).
    eapply progress_trans; [exact R1|]. eapply progress_evstep_trans; [exact R2|].
    unfold Walk, lin3w_wipe.CHr.
    rewrite sRuns_den, lin3d40_bridge.den_cons1.
    rewrite <- (app_nil_r (repeat Tp _)), rs_repP. cbn [rs].
    replace (N.to_nat (5 + 3 * rhoE + nE)) with (S (S (3 + (3 * N.to_nat rhoE + N.to_nat nE)))) by lia.
    apply evstep_refl.
 - split;[exact HB|]. split;[lia|].
   rewrite gapsR_new,denZ_cons. unfold runsA,runsB. rewrite Eq. reflexivity.
Qed.
End lin3e774_walklaw.

Module lin3e774_walk.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3e9_unit lin3e11_inv lin3e20_zone lin3e27_merge lin3e30_lv2 lin3e34_tr
 lin3e41_tow lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e665_align lin3e672_lean lin3e695_turn
 lin3e767_cross lin3e767_walk lin3e774_inside lin3e774_train lin3e774_walklaw.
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
 set (q:=S P). set (PE:=(2*q+2)%nat). set (A:=128*4^Z.of_nat P).
 set (K:=KR P). set (gs:=passGaps d r u h). set (L6:=sixGap P). set (cl:=dcl d).
 assert (Ep:PEof (dP d)=PE) by (unfold PEof,PE,q,P;(clear;lia)).
 unfold MRof in Hroom. fold q PE A K in Hroom.
 pose proof (proj1 EM) as HrE. rewrite Ep in HrE,PEv. fold P q A K in OG,PEv.
  pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
                ltac:(change (maxSN (FE PE tE)) with (LpN PE - 1)%N; clear - HrE; lia) ltac:(clear; lia)) as EU.
  rewrite N.sub_diag in EU.
  assert (Hroom' : (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N).
  { revert Hroom EU PEv Hg. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  pose proof (train_WR P s n G (gs ++ [L6]) g Bs s1 n1 Rem PE rhoE nE R ltac:(pose proof (proj1 D);unfold P;lia) HX EM Ep Hg Hroom') as HA.
  assert (EBl' : map Z.of_N (rev Bs) ++ [Z.of_N (5 + 3 * rhoE + nE)] =
                 X :: (map (fun x => K + 6 - 3 * x)%Z (map (valueAt d r u) (seq 0 h)) ++ [Z.of_N (5 + 3 * rhoE + nE)])).
  { rewrite EBl. unfold labels. rewrite EX,map_map. reflexivity. }
  destruct (newGs_vals Bs (5 + 3 * rhoE + nE)%N _ _ EBl') as [F1 F2].
  rewrite F2, map_app, map_map in HA. cbn [map] in HA.
  assert (EF : fst (newGs Bs (5 + 3 * rhoE + nE)%N) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EMp : map (fun x : Z => Z.to_N (K + 6 - 3 * x - 2)) (map (valueAt d r u) (seq 0 h)) =
                map (fun x : Z => Z.to_N (K + 4 - 3 * x)) (map (valueAt d r u) (seq 0 h))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EMp in HA.
  assert (E1 : Z.to_N (Z.of_N (5 + 3 * rhoE + nE) - 2) = Z.to_N ((A + 1) * rl + OGc q K true)).
  { f_equal. revert OG. generalize ((A + 1) * rl)%Z, (OGc q K true). clear. intros. lia. }
  assert (E2 : (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N =
               Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE))).
  { revert EU PEv Hroom'. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  rewrite E1, E2 in HA. unfold spentSlot,MRof. fold A q PE K. replace (Z.of_N g-4-(A*rl+PEc q K true-psi (FE PE tE) 0+Z.of_nat (cOv PE))) with (Z.of_N g-4-(A*rl+PEc q K true-psi (FE PE tE) 0)-Z.of_nat (cOv PE)) by ring.
  unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged. replace (S u-1)%nat with u by (clear - A E1 E2 EF EX F1 Hg K PE q rl;lia). exact HA.
Qed.
End lin3e774_walk.

Module lin3v12_ends.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m2_ahalf lin3m3_child
 lin3e17_val lin3e20_zone lin3e774_merge lin3e13_turn.
Theorem carry_merges P s n G i m P0 ct P' s2 uf inc c g G2 g2 l r :
  merges P s n G i m -> (4100 <= g)%N -> PEof P = S P0 ->
  childChk P0 i (g - 4) ct = Some (P', s2, uf, inc, c) ->
  (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
  cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *>
        trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> WOv (PEof P) *> [S0]^^(c + G2) *> r)) -[tm]->+
  cfgR l (N.to_nat (inc + m)) (enc (phiO P' (N.to_nat s2))) (tc t1 *> [S0]^^g2 *> r).
Proof.
  intros [Hr R] Hg EP HC HU Hg2. rename i into rhoE. rename m into nE.
  remember (PEof P) as PE eqn:EQ. clear EQ.
  pose proof (R g l (WOv PE *> [S0]^^(c + G2) *> r) Hg) as R1.
  eapply progress_trans; [exact R1|].
  pose proof (childChk_run P0 rhoE (g - 4) ct P' s2 uf inc c l [] (N.to_nat nE) G2 g2 r HC ltac:(lia) ltac:(lia)) as R2.
  cbn [ls] in R2.
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF. cbn [phiF fst].
  rewrite lin3d31_orbit.phiE_N, WOv_D7, lin3d31_orbit.phiO_N. subst PE.
  replace (N.to_nat (inc + nE)) with (N.to_nat inc + N.to_nat nE) by lia.
  exact R2.
Qed.
End lin3v12_ends.

Module lin3v12_mid.
Import lin3e15_ucls lin3e41_tow lin3e237_value lin3e257_div lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost lin3r_rules
 lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m3_child lin3r13_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e9_ret lin3e11_inv lin3e17_valb
 lin3e17_ret lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr lin3e276_enter lin3e525_tick lin3e257_gate lin3e582_route
 lin3e277_balance lin3e525_pass lin3e40_cross lin3e772_bounds lin3e767_cross lin3e767_merge lin3e772_merge lin3e38_sz lin3c9_glue lin3e103_asc
 lin3e223_place lin3e280_gap lin3e672_lean lin3v12_ends lin3e774_merge lin3e774_inside lin3e774_residue lin3e774_land lin3e230_enter.
Local Open Scope Z_scope.
Definition mergesAt d x :=
 let P:=dP d in let G:=(sixGap P-ue (dcl d))%N in
 forall a b, contactData P x G a b -> exists i m,merges P a b G i m /\ costData P x i m.
Lemma middle_at d x :
 LvD d -> RegSz (dP d) -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x) -> mergesAt d x.
Proof. intros D R M Gd a b C. exact (middle_merge d x a b D R M Gd C). Qed.
Lemma inside_at d x :
 LvD d -> RegSz (dP d) -> x mod mZ (dh d)=dc d -> 0<=x -> mergeRange (dP d) (ue (dcl d)) x -> mergesAt d x.
Proof.
 intros D R Res Pos Rng a b C.
 destruct (lin3e772_merge.merge_inside d x a b D R Res C Pos Rng) as (rho & m & M & Cost).
 exists rho,m. split;[|exact Cost]. split.
 - exact (proj1 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ 4100%N 0inf 0inf M ltac:(clear;lia)))).
 - intros g l rr Hg. exact (proj2 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ g l rr M Hg))).
Qed.
Definition midScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\
 0<=x /\ mergesAt d x /\
 x=outR d r (length rs).
Theorem enter_merges P s n G Gs g gf Bs s1 n1 Ge rhoE nE ct s2 inc :
 (1<=P)%nat -> Crosses P s n G Gs Bs s1 n1 Ge ->
 merges P s1 n1 Ge rhoE nE -> (4100<=g)%N ->
 childChk (2*P+3) rhoE (g-4) ct=Some (S (Pnx P),s2,4%nat,inc,debc (2*P+3)) ->
 (0<=thirdGap P gf)%Z -> (0<=U16' P)%Z ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros H (_ & _ & R) EM Hg HC Hy HU l Rt.
 assert (J:(Z.of_nat (debc (2*P+3))+U16' P<=Z.of_N gf)%Z) by (unfold thirdGap in Hy;lia).
 pose proof (carry_merges P s1 n1 Ge rhoE nE (2*P+3) ct
   (S (Pnx P)) s2 4 inc (debc (2*P+3)) g (N.to_nat gf-debc (2*P+3)) (N.to_nat (Z.to_N (thirdGap P gf)))
   (ls l (btoks Bs)) (den Rt 0inf) EM Hg ltac:(unfold PEof;lia) HC
   ltac:(change (Z.of_nat 4) with 4%Z;unfold U16' in HU,J;clear - HU J;lia)
   ltac:(change (Z.of_nat 4) with 4%Z;pose proof (Z2N.id _ Hy) as E;unfold thirdGap,U16' in *;clear - HU J E;lia)) as W.
 unfold upAt,denZ. cbn [runsZ]. rewrite trailRuns_den,denA_some by exact H.
 unfold runsB. rewrite sRuns_den,lin3d40_bridge.den_cons1.
 replace (debc (2*P+3)+(N.to_nat gf-debc (2*P+3)))%nat with (N.to_nat gf) in W by (clear - HU J;lia).
 eapply evstep_progress_trans;[apply R|exact W].
Qed.
Lemma mid_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 midScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 merges P a b h rho m /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E (D & Reg & Gap & Paid & _ & HM & _) S0 R.
 pose proof D as (HP & _ & Cl & LO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J).
 assert (K4:(4<=P)%nat) by (destruct Reg as [T _];unfold P;lia).
 fold P in Gap,Paid,HM,J.
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 fold P in Q,X,Z0,V. fold x in X,Z0.
 change (lastPaid P r rs) with x in HM.
 rewrite <-R in V.
 destruct Cl as (OK & Run & Bound).
 destruct (crossU_last (dcl d) P (gapsOf P rs) L s n G OK Run ltac:(lia) ltac:(lia) S0 V)
   as (Bs & a & b & HX & Hs1 & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite R in ERe,EU,EBl. rewrite Q in EBl. rewrite X in ERe,EU.
 assert (HL6:(126<=6*LpN P)%N) by (clear - K4;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia).
 assert (EL6:L=(6*LpN P)%N) by (unfold L;rewrite lin3e0_fastphi.LpF_eq;reflexivity).
 assert (CD:contactData P x (sixGap P-ue (dcl d)) a b).
 { change (sixGap P) with L. split;[exact Hs1|]. split;[rewrite EL6;clear - Bound HL6;lia|].
   split;[|exact EU]. unfold gz in ERe. revert ERe. rewrite EL6.
   generalize (bOf (S P) a). revert HL6 Bound. generalize (LpN P),(ue (dcl d)). clear. intros. lia. }
 destruct (HM a b CD) as (rho & m & M & O & A).
 fold P in M,O,A. change (sixGap P) with L in M.
 assert (EP:PEof P=E) by (unfold PEof,E;lia). rewrite EP in A.
 exists Bs,a,b,(L-ue (dcl d))%N,rho,m.
 split;[exact HX|]. split;[exact M|]. split;[|exact (conj O A)].
 unfold left_labels. rewrite EBl,<-(KR_KU P ltac:(lia)). reflexivity.
Qed.
Local Open Scope nat_scope.
Local Opaque token thirdGap further bigToken.
End lin3v12_mid.
