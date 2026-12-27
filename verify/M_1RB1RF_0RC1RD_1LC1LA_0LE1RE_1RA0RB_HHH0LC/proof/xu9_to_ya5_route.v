(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc
 d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e115_to_e362_gate e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil
 e16_to_e16_chk e17_to_e19_step e17_to_f74_low e184_to_e227_upper e19_to_e21_chk e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice
 e213_to_e221_partial e222_to_e364_carry e227_to_e335_child e22_aend_to_aend e239_to_e506_start e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge
 e27_to_xv8_fall e308_factor_to_test e30_to_e40_chk e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e35_to_e702_cancel e36_to_e78_old
 e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit
 e708_to_x04_series e732_to_v12_mid e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e774_to_e775_short e774_to_xu8_good e775_law_to_law
 e775_to_w45_switch e775_to_xu2_fall e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor
 exk_to_xt9_core f11_to_f80_f12_child f14_to_v04_gain f15_to_w59_price h92_to_x75_band h94_to_x28_fser m1_to_m2_reent v04_band_to_bsite
 v07_to_xb8_zeron v08_to_xs8_ladmarg v16_to_xt6_lser w45_to_w59_tail xd0_to_zg_restnum xd9_to_xv3_route xv3_to_ya5_walk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3xu9_lift.
(* The cascade at a stop's merge (pair two).  X = 4^PK, A = the merge's deficit.
   fam_base  : the stop's residue (goodE) holds for every seed of the cascade.
   base_drops: 352 X < 15 A <= 480 X, one theorem: strip 0 (to 472) leaves one marker, strip 1 (472..480) two, then the gap and the word WOv(2PK+3) or WOv(2PK+2). *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e525_tick
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok
 lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget
 lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base
 lin3e93_sweep lin3e775_clock lin3e775_finish lin3xh4_merge lin3xt9_core lin3e774_land lin3e775_base lin3e775_law lin3xu2_seed lin3xu2_fall
 lin3xu2_core lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit lin3xu9_price lin3xv3_num lin3xv3_price lin3ya5_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Opaque KR lin3e570_row.rowIn.
Lemma drops_h ka : (3<=ka)%nat -> (2<=hK ka /\ 4*hK ka+10<=PK ka)%nat.
Proof. intro K. pose proof (h_bd ka K). pose proof (P_l ka K) as L. unfold lK in L. pose proof (LpN_lin (ka-1)). lia. Qed.
Theorem fam_base ka x : (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> fam goodE (PK ka) (hK ka) x.
Proof.
 intros K R s [z E]. pose proof (mZ_pos (hK ka)) as M0.
 pose proof (base_seed ka (x-z*mZ (hK ka)) 24 K) as B. cbv zeta in B.
 assert (R1:(x-z*mZ (hK ka)) mod mZ (hK ka)=clK ka) by (replace (x-z*mZ (hK ka)) with (x+(-z)*mZ (hK ka)) by ring;rewrite Z.mod_add by lia;exact R).
 assert (Es:24*scale (PK ka)-chargeAt (PK ka) (x-z*mZ (hK ka))=s).
 { rewrite E. unfold lowStart,chargeAt. rewrite (scaleS (S (hK ka))). change (mZ (hK ka)) with (scale (S (hK ka))). ring. }
 rewrite Es in B. exact (B R1).
Qed.
(* a Walk whose markers read as the head hd and the trail vs, g in front of what stands behind the drops *)
Definition dropEndG (Rear:list N->N->nat->nat->list run->list run->Prop) ka j l (Bs0:list nat) src (R:list run) := exists hd vs g p rest Rt Bs,
 length vs=j /\ (L6K ka<=hd)%N /\ lin3e707_token.broad ka hd /\ Rear vs g p rest Rt R /\ ge2 Bs /\
 lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf /\
 src -[tm]->+ Walk (ls l Bs0) Bs (g+2)%N Rt.
Definition dropEnd ka := dropEndG (dropsRearR ka) ka.
Definition gapSize ka w := 2*p4 (upperP ka)<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Lemma upper_square ka : (3<=ka)%nat -> 4096*(scale (PK ka)*scale (PK ka))<=p4 (upperP ka).
Proof.
 intro K. set (P:=PK ka).
 pose proof (compare_p4 (S (S (sizeM ka))) (upperP ka) ltac:(rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia)) as L2.
 rewrite !fourS in L2. rewrite (p4_eq (sizeM ka)) in L2. unfold sizeM,PEof in L2. fold P in L2.
 replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4) in L2 by lia.
 rewrite !Z.pow_add_r in L2 by lia. change (4^4) with 256 in L2. fold (scale P) in L2. lia.
Qed.
(* from a slot visit to the walk, any strip *)
Theorem slot_drops (Price:nat->nat->Prop) ka x a b e j (Bs0:list nat) l w R src : let P:=PK ka in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> lin3xt9_core.ddSlot P x e a b -> (hK ka+j<P)%nat -> onStrip P j x -> 15*chargeAt P x<=480*scale P -> (4100<=w)%nat ->
 (forall ws q n T v i m,fallsTo P j x ws q n T v -> -T<=8*scale P -> bill q n T true (T+scale (S q)) i m -> 0<=shortCost q n T<=Z.of_nat w-4 /\ Price (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))) ->
 src=pos P a b (sixGap P-e) P (ls l Bs0) (Dd *> [S0]^^w *> den R 0inf) ->
 dropEndG (dropsRearG Price ka) ka j l Bs0 src R.
Proof.
 intros P K Mod Slot J Str Hi W41 Pay ->.
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 pose proof (proj1 Slot) as E0. pose proof Slot as [_ C]. pose proof (scale_pos P) as Xp.
 set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq.
 assert (Hv:6*Z.of_N (LpN P)+2<=KR P-3*x+6) by (unfold chargeAt in Hi;(clear - EK Ep Hi LA Mod P Pe h; lia)).
 assert (Jp:(P0K ka+1<=P-j)%nat).
 { pose proof Str as [Top _]. destruct (Nat.le_gt_cases (P0K ka+1) (P-j)) as [Q|Q];[exact Q|exfalso].
   assert (J2:(2<=j)%nat) by (pose proof (Nat2Z.is_nonneg 0);assert ((3<=P0K ka)%nat) by (clear - Big P Pe h; lia);(clear - Big P Pe Q h;lia)).
   destruct j as [|[|j]];[(clear - J2;lia)|(clear - J2;lia)|]. cbn [raise] in Top. pose proof (raise_nonneg j (P-1-1)) as Rn. pose proof (scale_pos (S (P-1))) as Q1.
   replace (S (P-1)) with P in * by (clear - Big P h; lia). unfold lowStart in Top. rewrite !scaleS in Top. (clear - AB Ep Hi LA P Rn Top h; lia). }
 pose proof (scale_mono (P0K ka) (P-j) ltac:(lia)) as Lm. pose proof (LpN_Z (P-j)) as Lz. fold (scale (S (P-j))) in Lz. rewrite scaleS in Lz.
 pose proof (scale_mono (P0K ka) P ltac:((clear - Big P Pe h; lia))) as Lm2. pose proof (LpN_lin (P-j)) as Lp5.
 assert (B1:p4 (P0K ka)+2<=6*Z.of_N (LpN (P-j))+2) by (clear - Big Eo Jp Lm Lp5 Lz P Pe h; lia).
 assert (B2:p4 (P0K ka)+2<=KR P-3*x+6) by (clear - AB EK Eo Ep Hv LA Lm2 Mod NA P Pe h; lia).
 assert (B3:KR P-3*x+6+3*scale P<=64*p4 P).
 { rewrite Ep. pose proof (raise_nonneg j P). destruct Str as [Top _]. unfold lowStart,chargeAt in Top. (clear - AB EK Ep H Hv LA Mod P Pe Top h; lia). }
 assert (B4:6*Z.of_N (LpN P)+2+3*scale P<=64*p4 P) by (rewrite Ep;(clear - AB Ep LA P h; lia)).
 pose proof (slot_visit goodE res_goodE P h x a b e j (p4 (P0K ka)+2) (64*p4 P) Rg (proj1 (drops_h ka K)) J (fam_base ka x K Mod) Slot Str
   B1 B2 B3 B4) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & Ch & (Nl & T8 & Tm & Mk) & Hd).
 pose proof (fun i m=>Pay ws q n T v i m Fl T8) as Pay1. destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). pose proof (upper_square ka K) as Up. fold P in Up.
 destruct (drop_walk Price ka _ j ws q n T v w R ltac:(fold P;(clear - Big J Jp P Pe h; lia)) ltac:(fold P;(clear - Big Hn J Jp P Pe Sum h; lia)) Hn Nl ltac:(unfold marginSize in Tn;(clear - Big P Pe Tm Tn h; lia)) T8 Tm V6 Up ltac:(fold P;(clear - AB Ep J Jp LA NA P Pe h; lia)) ltac:(fold P;(clear - AB P;lia)) W41 Pay1 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
 destruct (marker_trail ka (p4 (P0K ka)) ws v g Rt V6 W6 Mk ltac:(clear;lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists (Z.to_N v::leftOf ws).
 split;[rewrite Lv;exact Lw|]. split;[rewrite Eh;rewrite lin3e0_fastphi.LpF_eq;fold P;(clear - AB Big EK Eh Ep Hd Hv J Jp LA NA P Pe h; lia)|]. split;[exact Bh|]. split.
 { unfold dropsRearG. fold P. split;[(clear - Lv Lw P Pj h; lia)|]. split;[(clear - AB Big EK Ep Hd Hv J Jp LA NA P Pe Pj h; lia)|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
 split.
 { constructor;[(clear - AB Big EK Ep Hd Hv J Jp LA NA P Pe V6 h; lia)|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. (clear - AB Big EK Ep Hd Hv Hz J Jp LA NA P Pe h; lia). }
 split;[exact Gap|]. exact (Run (ls l Bs0)).
Qed.
Lemma gap_wide ka w : (3<=ka)%nat -> gapSize ka w -> gapSizeR ka w.
Proof.
 intros K ((G1 & G2) & G3). pose proof (upper_square ka K) as U. change (scale (PK ka)) with (4^Z.of_nat (PK ka)) in U. rewrite <-!p4_eq in U.
 assert (0<=p4 (PK ka)*p4 (PK ka)) by apply Z.square_nonneg. split;[lia|exact G3].
Qed.
(* the same from the contact of a merge: x = remT, c = its deficit *)
Theorem base_ends (Price:nat->nat->Prop) ka i t j w :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t -> (j<=1)%nat -> onStrip (PK ka) j (remT ka i (2+t)) -> 15*deficit ka i (2+t)<=480*scale (PK ka) -> (4100<=w)%nat ->
 (forall ws q n T v i0 m,fallsTo (PK ka) j (remT ka i (2+t)) ws q n T v -> -T<=8*scale (PK ka) -> bill q n T true (T+scale (S q)) i0 m -> 0<=shortCost q n T<=Z.of_nat w-4 /\ Price (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))) ->
 forall l R,dropEndG (dropsRearG Price ka) ka j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data J St Hi W Pay l R. pose proof (base_contact ka i t K Data) as C. cbv zeta in C. pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *. destruct (drops_h ka K) as [H2 H4]. fold P in H4.
 refine (slot_drops Price ka x (exS P (Z.to_N x)) (exN P (Z.to_N x)) 4 j (btoks (blocks ka i t)) l w R _ K Mod (conj _ C) ltac:(clear - H2 H4 J P x;lia) St Hi W Pay _);[(clear;lia)|].
 unfold before_merge,pos,Arr,trainS,sixGap. fold P x. rewrite lin3e0_fastphi.LpF_eq,?Nat2N.id. reflexivity.
Qed.
Lemma strip_two P x : (1<=P)%nat -> 352*scale P<15*chargeAt P x<=480*scale P -> exists j,(j<=1)%nat /\ onStrip P j x /\ (j=0%nat -> 15*chargeAt P x<=472*scale P).
Proof.
 intros B H. pose proof (scale_pos P) as Xp. destruct (Z_le_gt_dec (15*chargeAt P x) (472*scale P)) as [A|A];[exists 0%nat|exists 1%nat];(split;[lia|]);(split;[|lia]);unfold onStrip,lowStart;cbn [raise];
  replace (S (P-1)) with P by lia;rewrite ?scaleS;split;lia.
Qed.
(* the numbers every pay asks *)
Lemma size_nums ka : (3<=ka)%nat -> let P:=PK ka in (4<=P)%nat /\ 1000000<=scale P /\ p4 (P0K ka)<=scale P /\ 100<=p4 (upperP ka) /\ 1000000*scale P<=scale P*scale P /\ Z.of_nat P<=scale P.
Proof.
 intro K. pose proof (regP ka K) as Rg. pose proof (n_A (PK ka) Rg) as NA. fold (scale (PK ka)) in NA. pose proof (A_big (PK ka) Rg) as AB. fold (scale (PK ka)) in AB. pose proof (proj1 Rg) as Big. pose proof (upper_square ka K) as U. cbv zeta.
 pose proof (scale_mono (P0K ka) (PK ka) ltac:(unfold PK;lia)) as M. rewrite (p4_eq (P0K ka)). fold (scale (P0K ka)).
 assert (XX:1000000*scale (PK ka)<=scale (PK ka)*scale (PK ka)) by (apply Z.mul_le_mono_nonneg_r;lia). repeat split;lia.
Qed.
Theorem base_drops ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 352*4^Z.of_nat (PK ka)<15*deficit ka i (2+t)<=480*4^Z.of_nat (PK ka) ->
 forall l w R,gapSize ka w -> exists j,(j<=1)%nat /\ dropEnd ka j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data Hi l w R W. pose proof W as ((W1 & W2) & W4). destruct (size_nums ka K) as (Big & XB & PX & Y & XX & _). pose proof (upper_square ka K) as U.
 destruct (strip_two (PK ka) (remT ka i (2+t)) ltac:(lia) Hi) as (j & J & St & _). exists j. split;[exact J|].
 refine (base_ends _ ka i t j w K V Data J St (proj2 Hi) ltac:(lia) _ l R). intros ws q n T v i0 m (_ & _ & _ & N & Sum & Tn & _) T8 Bi.
 refine (pay_both ka q n T i0 m w ltac:(clear - Big J Sum;lia) ltac:(unfold marginSize in Tn;(clear - Big Tn;lia)) Bi (bill_wide ka q n T w ltac:(clear - Big J Sum;lia) (proj2 N) T8 XB PX ltac:(clear - Big J U W1 W4;lia)) Y W2 W4).
Qed.
End lin3xu9_lift.

Module lin3xu9_high.
(* The cascade in front of a lean closing gap (a CrossTwo stop in the six-gap; X = 4^PK, A = the merge's deficit two indices on, 32 X < A).
   first_high : the climber drops the marker of the closing gap and stands behind the surviving marker 6 LpN P + 2: `highSlot`.
   high_drops : on strip j = S i the walk leaves the lean head 6 LpN P, then i+1 dropped markers, a gap and the word WOv(p+1), p + i + 1 = 2 PK + 2
   (dropsRear). *)
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3e15_psi lin3s7_blk lin3e9_unit lin3e9_inv
 lin3e12_ret lin3e17_val lin3e17_word lin3e17_law lin3e17_ret lin3m2_ahalf lin3t_round lin3e20_asc lin3e22_aend lin3e24_end lin3e24_law lin3e24_coord
 lin3e35_hcr lin3e35_kap lin3e35_wok lin3e35_cst lin3e28_merge lin3e40_w4 lin3e525_tick lin3e767_cross lin3e774_residue lin3e774_clock lin3e774_switch
 lin3e772_res lin3e775_bill lin3e775_short lin3e775_end lin3e775_finish lin3e775_walk lin3e775_drop lin3e775_base lin3v04_land lin3v04_base
 lin3e108_end lin3e772_index lin3xd9_head lin3e93_sweep lin3e223_place lin3e774_land lin3e775_seed lin3e775_clock lin3e38_sz lin3xu2_seed lin3xu2_fall
 lin3xu2_core lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit lin3xu9_price lin3xv3_num lin3xv3_price lin3ya5_price.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Theorem first_high ka d s n G :
 let P:=PK ka in let q:=(P-1)%nat in let x:=UKg P-d in
 (3<=ka)%nat -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P ->
 (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N -> UKg P-Z.of_N (G-bOf (S P) s)=d ->
 LandP q (Z.to_N (UKg q-d)) -> 0<=UKg q-d ->
 exists a b,highSlot P x a b (6*LpN P-4) /\
 forall l0 Bs rr,Arr l0 Bs P s n G (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) rr)) -[tm]->*
  pos q a b (6*LpN P-4) P (ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs))) rr.
Proof.
 intros P q x K Lo Up Hs Hb Hd HL Hr0.
 destruct (scaleP ka K) as (r & R & H & H3 & B). fold P in R,H,H3.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 pose proof (LpN_ge5 P ltac:(lia)) as L5.
 (* The first descent, contact marker. *)
 assert (Hge:(4096<=6*LpN P)%N).
 { pose proof (pow4_L P) as E. fold (scale (S P)) in E.
   assert (scale 9<=scale (S P)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   change (scale 9) with 262144 in *. lia. }
 set (g0:=(G-bOf (S P) s)%N) in *.
 assert (Eg:Z.of_N g0=UKg (S q)-d) by (rewrite <-R;lia).
 destruct (fresh_gap q g0 d ltac:(lia) Eg ltac:((clear - Hr0; lia))) as [Hb1 Er].
 set (f:=freshN (S q)) in *.
 assert (Er':(g0-bOf (S q) f)%N=Z.to_N (UKg q-d)) by (clear - Er P f g0;lia).
 rewrite <-Er' in HL.
 pose proof (fun l rr => e9_unit q ltac:(lia) f 2 g0 (6*LpN P) l rr (fresh_le (S q)) Hb1 HL Hge) as U. cbv zeta in U.
 set (rr0:=(g0-bOf (S q) f)%N) in *.
 destruct (U 0inf 0inf) as (Hs' & _ & EU & EO & _).
 set (s':=exS q rr0) in *. set (n':=exN q rr0) in *.
 pose proof (KR_UKg q ltac:((clear - B; lia))) as EKR. pose proof (KR_KU q ltac:(lia)) as EKU.
 set (G2:=(6*LpN P-4)%N).
 set (rr1:=0) in *.
 assert (EA:lowAim q s' G2=lowStart P x+2*scale (S P)).
 { pose proof (regP ka K) as Rg. fold P in Rg. pose proof (UKg_C P) as UC. rewrite (UoN_R P Rg),(KdC_R P Rg) in UC.
   pose proof (UKg_gen q ltac:(lia)) as UK0. change (lin3e9_inv.kap q) with (kapG 3 q) in UK0. pose proof (KR_R P Rg) as KP.
   pose proof (LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. pose proof (LpN_S q) as LS. rewrite <-R in LS.
   unfold lowAim,lowStart,chargeAt. rewrite (low_correction q ltac:(clear - B;lia)),(scaleS P). unfold x,G2. (clear - EKR EO Er Er' Hd Hge LP LS Lo P R UC UK0 Up f g0 rr0 s' x; lia). }
 exists s',n'. split.
 - unfold highSlot. replace (P-1)%nat with q by (clear - B Er' Hge P R f g0 rr0; lia). split;[lia|]. split;[rewrite R;exact Hs'|]. split;[unfold lowStart;rewrite scaleS;pose proof (scale_pos P);lia|]. split;[exact EA|].
   unfold label. unfold x. pose proof (KR_KU q ltac:(lia)). pose proof (KR_UKg P ltac:(lia)). rewrite R in *. (clear - EKR EU Er Er' H0 H1 P f g0 n' rr0 s'; lia).
 - intros l0 Bs rr.
 (* the path *)
 pose proof (flevel_bOf (S P) s G ltac:((clear - B Hge P R; lia)) Hb) as Ef.
 destruct (lin3s3_fdesc.flevel_spec (S P) t1 s G _ (ls l0 (btoks Bs)) (N.to_nat n)
   (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) rr))
   (or_intror eq_refl) ltac:((clear - B Hge P R; lia)) Hs Ef) as (_ & R1).
 unfold Arr. eapply evstep_trans;[exact R1|]. clear R1.
 fold g0. replace (S P-1)%nat with (S q) by (clear - B Er' Hge P R f g0 rr0; lia).
 pose proof (U (ls (ls l0 (btoks Bs)) [2;6+3*N.to_nat s+N.to_nat n]%nat)
   (trainR (map N.to_nat (dtsN P)) rr)) as (_ & _ & _ & _ & R2).
 cbn [trailR].
 replace (2 * Lp (S q) - 2)%nat with (N.to_nat f) by (unfold f,freshN;rewrite Nat2N.id;reflexivity).
 eapply evstep_trans;[exact R2|]. clear R2.
 replace (6+3*N.to_nat f+N.to_nat 2)%nat with (N.to_nat (6*LpN P+2)).
 2:{ pose proof (fresh_block (S q)) as F. fold f in F. rewrite <-R in F. rewrite LpN_eq. (clear - Er' F Hge P f g0 rr0; lia). }
 set (l1:=ls (ls (ls l0 (btoks Bs)) _) _).
 assert (El:l1=ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs))).
 { unfold l1. rewrite !btoks_cons,!ls_app3. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by (clear; lia). reflexivity. }
 rewrite El. unfold pos. exact (evstep_refl _ _).
Qed.
Theorem high_drops ka d s n G i (w:nat) R :
 let P:=PK ka in let q:=(P-1)%nat in let x:=UKg P-d in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P -> (S i<=P0K ka)%nat -> onStrip P (S i) x ->
 (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N -> UKg P-Z.of_N (G-bOf (S P) s)=d ->
 LandP q (Z.to_N (UKg q-d)) -> 0<=UKg q-d -> gapSizeR ka w ->
 exists vs g p rest Rt blk,
 length vs=S i /\ dropsRearR ka vs g p rest Rt R /\ ge2 blk /\
 lin3e9_ret.gapsR blk ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat (6*LpN P)) *> den (lin3e20_zone.trailRuns (vs++[g]) Rt) 0inf /\
 forall l0 Bs,Arr l0 Bs P s n G (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^w *> den R 0inf))) -[tm]->+
  Walk l0 (blk++(6+3*s+n)%N::Bs) (g+2)%N Rt.
Proof.
 intros P q x K Mod Lo Up I2 Str Hs Hb Hd HL Hr0 [W W4].
 destruct (first_high ka d s n G K Lo Up Hs Hb Hd HL Hr0) as (a & b & Slot & Go).
 fold P in Slot,Go. fold q in Go. fold x in Slot.
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 pose proof (scale_pos P) as Xp. destruct (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4. set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq. fold P in W. rewrite Ep in W.
 pose proof (scale_mono (P0K ka) (P-S i) ltac:((clear - Big Hd I2 P Pe h x; lia))) as Lm. pose proof (LpN_Z (P-S i)) as Lz. fold (scale (S (P-S i))) in Lz. rewrite scaleS in Lz.
 pose proof (scale_mono (P0K ka) P ltac:((clear - Big Hd P Pe h x; lia))) as Lm2.
 pose proof (high_visit goodE res_goodE P h x a b (6*LpN P-4)%N i (p4 (P0K ka)+2) (64*p4 P) H2 ltac:(clear - Big H4 Hd I2 P Pe h x;lia) (lin3xu9_lift.fam_base ka x K Mod) Slot Str) as Vis.
 assert (C:4*x=chargeAt P x-12*Z.of_nat P-16) by (unfold chargeAt;lia).
 specialize (Vis ltac:((clear - AB Big C Eo Ep Hd LA Lm Lo Lz P Pe h x; lia)) ltac:(rewrite Ep;(clear - AB Big C EK Eo Ep Hb Hd LA Lm2 Lo P Pe Up h x; lia)) ltac:(rewrite Ep;(clear - AB Big C Ep Hd LA Lo P h x; lia))).
 destruct (cascadeH P i x) as [ws [[[q1 n1] T] v]]. destruct Vis as (Fl & Ch & (Nl & T8 & Tm & Mk)).
 pose proof (run_small P x i _ _ _ _ _ ltac:(clear - AB Big C Ep Hd I2 LA Lo P Pe h x;lia) Str Fl T8) as Tn2.
 destruct (lin3xu9_lift.size_nums ka K) as (_ & XB & PX & Y1 & XX & _). fold P in XB,PX,XX. assert (W41:(4100<=w)%nat) by (clear - W XB XX;lia).
 pose proof (fun i0 m (Bi:bill q1 n1 T true (T+scale (S q1)) i0 m)=>pay_both ka q1 n1 T i0 m w ltac:(destruct Fl as (_ & _ & _ & N0 & S0 & _);clear - N0 S0 I2 Pe Big;lia) ltac:(destruct Fl as (_ & _ & _ & _ & _ & Tn & _);unfold lin3e774_residue.marginSize in Tn;clear - Tn;lia) Bi
   (bill_small ka q1 n1 T w ltac:(destruct Fl as (_ & _ & _ & N0 & S0 & _);fold P;clear - N0 S0 I2 Pe Big;lia) (proj2 (proj1 (proj2 (proj2 (proj2 Fl))))) Tn2 XB PX (proj1 W)) Y1 (proj2 W) W4) as Pay1.
 destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). cbn [length] in Lw. pose proof (lin3xu9_lift.upper_square ka K) as Upq. fold P in Upq.
 destruct (drop_walk (wordPriceR ka) ka _ (S i) ws q1 n1 T v w R ltac:(fold P;(clear - AB Big C Ep Hd Hn I2 LA Lo Lw P Pe Sum h x; lia)) ltac:(fold P;(clear - AB Big C Ep Hd Hn I2 LA Lo P Pe Sum h x; lia)) Hn Nl ltac:(unfold lin3e774_residue.marginSize in Tn;(clear - AB Big C Ep Hd Hn LA Lo P Pe Sum Tm Tn h x; lia)) T8 Tm V6 Upq ltac:(fold P;(clear - AB Big C Ep Hd LA Lo P Pe Up h x; lia)) ltac:(fold P;(clear - AB P; lia)) W41 Pay1 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
 pose proof (Forall_inv W6) as S6. pose proof (Forall_inv_tail W6) as W6'.
 assert (Mk':Forall (fun m=>p4 (P0K ka)+2<=m<=64*p4 P) ((sixLabel P::ws)++[v])).
 { cbn [app]. constructor;[unfold sixLabel;rewrite Ep;(clear - AB Big C Eo Ep Hd LA Lm2 Lo P h x; lia)|exact Mk]. }
 destruct (marker_trail ka (p4 (P0K ka)) (sixLabel P::ws) v g Rt V6 W6 Mk' ltac:(clear;lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 cbn [List.hd] in Eh.
 assert (E6:hd=(6*LpN P)%N) by (rewrite Eh;unfold sixLabel;(clear - C P; lia)). clear Eh. rewrite E6 in Gap,Bv. clear E6 hd.
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 exists vs. exists g. exists p. exists rest. exists Rt. exists (Z.to_N v::leftOf (sixLabel P::ws)).
 split;[rewrite Lv;cbn [length];(clear - Big Hd Lw P h x; lia)|]. split.
 { unfold dropsRearR,dropsRearG. fold P. split;[rewrite Lv;cbn [length];(clear - Big Hd Lw P Pj h x; lia)|]. split;[(clear - AB Big C Ep Hd Hn I2 LA Lo P Pe Pj Sum h x; lia)|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
 split.
 { constructor;[(clear - AB Big C Ep Hd Hn I2 LA Lo Lw P Pe Pj Sum V6 h x; lia)|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. (clear - AB Big C Ep Hd Hn Hz I2 LA Lo Lw P Pe Pj Sum h x; lia). }
 split;[exact Gap|]. intros l0 Bs.
 eapply evstep_progress_trans;[exact (Go l0 Bs _)|].
 pose proof (Run (ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs)))) as Run'. unfold Walk in *.
 match goal with |- _ -[tm]->+ ?X => match type of Run' with _ -[tm]->+ ?Y => replace X with Y;[exact Run'|] end end.
 f_equal. unfold leftOf. cbn [map rev]. replace (Z.to_N (sixLabel P)) with (6*LpN P+2)%N by (unfold sixLabel;(clear - AB Big C Ep Hd Hn LA Lo P Pe Pj Sum h x; lia)).
 rewrite <-app_comm_cons,<-app_assoc. cbn [app]. rewrite app_comm_cons,btoks_app,ls_app3. reflexivity.
Qed.
End lin3xu9_high.

Module lin3xu9_hstep.
(* The closing gap of a CrossTwo stop as one step of the trail, strips 1..3 of the cascade (480 X < 15 A <= 511.375 X), any number of dropped markers.
   After it stands a trail one turn on whose head is the lean gap 6 LpN P. *)
(* the window of x gives everything about the drop d = UKg P - x at scale q = P-1 *)
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child
 lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e20_asc lin3e20_zone lin3e26_step lin3e26_chk lin3e24_end lin3e32_scal lin3e33_trunc
 lin3e35_hcr lin3e36_res lin3e21_res lin3e36_deb lin3e36_resK lin3e83_law lin3e35_cst lin3e35_wok lin3e92_crossz lin3e30_gen lin3e35_size lin3e37_lean
 lin3e92_inv lin3e94_reg lin3e94_trunc lin3e108_end lin3e108_l1 lin3e108_l1s lin3e35_kap lin3e0_fastphi lin3e17_ret lin3m2_ahalf lin3d28_dd
 lin3e17_val lin3e774_residue lin3e772_index lin3v04_land lin3f01_enter lin3xd9_head lin3xd9_step lin3e93_sweep lin3e223_place lin3xu2_seed
 lin3xu2_core lin3xu9_high lin3xv3_num.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR lin3e35_kap.P0K.
Lemma high_room ka x : (3<=ka)%nat ->
 let P:=PK ka in let q:=(P-1)%nat in let d:=UKg P-x in
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P ->
 RangeZ q (UKg q-d) /\ 0<=d /\ 0<=UKg q-d.
Proof.
 intros K P q d Low Pos. destruct (scaleP ka K) as (r & R & _ & _ & B). fold P in R.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 pose proof (kap_K ka K) as A. fold P in A.
 unfold chargeAt in Pos,Low. fold P in Pos,Low.
 pose proof (AP_UKg q ltac:(lia)) as Aq. pose proof (UKg_gen q ltac:(lia)) as Uq. pose proof (kap_kapG q) as Kq. rewrite Kq in Uq.
 pose proof (kapG_le 3 q) as Kl.
 assert (UP:UKg P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by (rewrite UKg_gen,A by lia;lia).
 pose proof (pow4_L P) as Sp. fold (scale (S P)) in Sp. rewrite scaleS in Sp.
 pose proof (pow4_L q) as Sq. fold (scale (S q)) in Sq. rewrite <-R in Sq.
 assert (Bg:1000*Z.of_nat P<=scale P).
 { pose proof (LpN_lin (q-6)) as L. pose proof (pow4_L (q-6)) as E. fold (scale (S (q-6))) in E.
   rewrite R. replace (S q) with (6+S (q-6))%nat by lia. rewrite scale_add. change (scale 6) with 4096. lia. }
 unfold d. unfold RangeZ,RloN. change (4^Z.of_nat (S q)) with (scale (S q)). rewrite <-R.
 clear Kq A. lia.
Qed.
Section MS.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0v := (P0K ka).
Notation dv := (dK ka).
Notation G0v := (G0K ka).
Notation kcv := (lin3e36_res.kcK ka).
Notation cr := (crK ka).
Notation c1v := (c1Z P0v dv kcv).
Notation kpv := (kpZ P0v kcv).
Notation Pv := (PK ka).
Theorem high_step i0 a m (w:nat) Rr lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (S m + 1) -> capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in let x := remT ka (i + 2) (m + 3) in
  valOKh ka (i + 2) (m + 3) ->
  32*scale Pv+64*Z.of_nat Pv+1000<=chargeAt Pv x -> 2*chargeAt Pv x<=69*scale Pv -> (S i0<=P0K ka)%nat -> onStrip Pv (S i0) x ->
  gapSizeR ka w ->
  TrL ka a (S m) (6 * LpN Pv)%N [] (trainRuns Pv w Rr) (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists vs g p rest Rt cf', cf -[tm]->+ cf' /\ length vs=S i0 /\ dropsRearR ka vs g p rest Rt Rr /\
   TrL ka (a + 2) (m + 1) (L6K ka) [] (trailRuns (vs++[g]) Rt) lb cf'.
Proof.
  intros Ha Hm2 Hm1 i He Hcap t x Val Lo Up I2 Str W HI. unfold TrL, TrS, InvS in HI. cbn [runsT runsL] in HI. fold i in HI.
  pose proof (ResOK_K ka nn Hk Hfit 1 a Ha ltac:(lia)) as HRes.
  cbn [chks] in HRes, HI. unfold chk6 in HRes, HI. cbn [resS26] in HI.
  assert (HP0 : (2 <= P0v)%nat) by (pose proof (P0_ge ka Hk); lia).
  assert (HPv : (1 <= Pv)%nat) by (unfold PK; lia).
  assert (He1 : expOK i (m + 1)) by (unfold expOK in *; lia).
  assert (He2 : expOK i (m + 2)) by (unfold expOK in *; lia).
  assert (He3 : expOK (i + 2) (m + 3)) by (unfold expOK in *; lia).
  pose proof (KR_UKg Pv HPv) as EKR.
  assert (ERe : reOf cr (remT ka i (m + 2)) = x).
  { rewrite (remT_re ka Hk i (m + 2) ltac:(lia) He2). unfold x. f_equal. lia. }
  set (d := UKg Pv - x).
  destruct (scaleP ka Hk) as (q & Eq & H & H3 & B).
  destruct (high_room ka x Hk Lo Up) as (HRg & Dlo & Hd0).
  replace (Pv - 1)%nat with q in HRg, Hd0 by lia. fold d in HRg, Dlo, Hd0.
  pose proof (scale_pos Pv) as Sp0.
  pose proof (remT_resH ka Hk (i + 2) (m + 3) ltac:(lia) Val) as Mod. fold x in Mod.
  assert (HLK : LandP q (Z.to_N (UKg q - d))).
  { replace (UKg q - d) with (x - UKg Pv + UKg q) by (unfold d; ring).
    apply (land_down Pv q (hK ka) (clK ka) x ltac:(clear - B;lia) (wok_K ka Hk) ltac:(clear - H;lia) ltac:(clear - Eq Ha x;lia) Mod).
    replace (x - UKg Pv + UKg q) with (UKg q - d) by (unfold d; ring). exact HRg. }
  (* the state in front of the last gap *)
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  pose proof HT as (Hcls & Hrng & Hgeo & _).
  assert (Hm : (1 <= m < length (rzT ka i (S m)))%nat) by (rewrite rzT_len; lia).
  assert (Erm : nth m (rzT ka i (S m)) 0 = remT ka i (m + 2)) by (apply (nth_rzT ka i (S m) m); (clear; lia)).
  assert (Elast : last (firstn m (rzT ka i (S m))) 0 = remT ka i (m + 1)).
  { rewrite (firstn_rzT ka i (S m) m ltac:(lia)). apply rzT_last. lia. }
  assert (Hcap' : 1021 * vv cr (last (firstn m (rzT ka i (S m))) 0) <= 255 * (AP Pv + 1) + cr).
  { rewrite Elast. apply (cap26_closed ka Hk i (m + 1) ltac:(clear - Hm i;lia) He1). replace (S (m + 1)) with (m + 2)%nat by lia. exact Hcap. }
  assert (Esk : skipn (S m) (rzT ka i (S m)) = []) by (apply skipn_all2; rewrite rzT_len; lia).
  set (rzp := firstn m (rzT ka i (S m))) in *.
  assert (Hrm : RangeZ Pv (remT ka i (m + 2))).
  { rewrite <- Erm. rewrite Forall_forall in Hrng. apply Hrng. apply nth_In. clear - Hm i;lia. }
  pose proof (gap_big Pv _ HPv (hl_K ka Hk) Hrm) as Hgb.
  pose proof (re_at cr _ m Hgeo Hm) as Ere. fold rzp in Ere. rewrite Erm in Ere.
  set (re := reOf cr (last rzp 0)) in *.
  assert (Hrm0 : 0 <= remT ka i (m + 2)) by (destruct Hrm as [Hl0 _]; lia).
  assert (HTp : TrG Pv (hK ka) (clK ka) cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [(clear - Hm i;lia)|]. intro E. rewrite E in Hm. cbn in Hm. lia. }
  destruct (re_class_range Pv (hK ka) (clK ka) cr rzp HPv HTp Hnep (res_K ka Hk) Hcap') as [Hcl Hrg]. fold re in Hcl, Hrg.
  assert (Hre0 : 0 <= re) by (destruct Hrg as [Hl0 _]; (clear - Ha Hcl Hl0 Mod re x; lia)).
  assert (HLd : LandP Pv (Z.to_N re)).
  { apply (Wok_land Pv (hK ka) (clK ka) (Z.to_N re) (wok_K ka Hk)); rewrite Z2N.id by exact Hre0; assumption. }
  destruct (e9_child Pv HPv (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _).
  rewrite Z2N.id in HbO by exact Hre0.
  set (s1 := exS Pv (Z.to_N re)) in *. set (n1 := exN Pv (Z.to_N re)).
  pose proof (hcr0_K ka Hk) as Hcr0.
  assert (Erv : x = 4 * re - 3 * remT ka i (m + 2)) by (rewrite <- ERe, reOf_val, Ere; ring).
  set (G := Z.to_N (KR Pv - 3 * remT ka i (m + 2))) in *.
  assert (Hb : (bOf (S Pv) s1 <= G)%N) by (unfold G; clear - HbO Hgb Hre0 Hrm0 Ere Hcr0; lia).
  assert (Ed : UKg Pv - Z.of_N (G - bOf (S Pv) s1) = d).
  { unfold d, G. rewrite Erv. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia. }
  assert (ExU : UKg Pv - d = x) by (unfold d; ring).
  destruct (high_drops ka d s1 n1 G i0 w Rr Hk ltac:(rewrite ExU;exact Mod) ltac:(rewrite ExU;exact Lo) ltac:(rewrite ExU;exact Up) I2 ltac:(rewrite ExU;exact Str) Hs1 Hb Ed
    ltac:(replace (Pv - 1)%nat with q by (clear - B Eq i re rzp s1; lia); exact HLK) ltac:(replace (Pv - 1)%nat with q by (clear - B Eq i re rzp s1; lia); exact Hd0) W) as (vs & g & p & rest & Rt & blk & Lv & Rear & Gb & Gap & Mrun).
  destruct (e33_run P0v (hK ka) (clK ka) c1v kpv kcv (hl_K ka Hk) (wok_K ka Hk) cr (hcr_K ka Hk kcv (debc_K ka Hk)) (res_K ka Hk)
              (hu_K ka Hk) HP0 (debB_K ka Hk) Hcr0
              _ _ _ _ _ _ _ _ lb _ _ _ _ _ cf m blk (g+2)%N Rt
              (6 * LpN Pv)%N (trailRuns (vs++[g]) Rt) HRes HI Hm Hcap') as (cf' & Run & HI' & _).
  - exact Gb.
  - clear;lia.
  - intros l0 Bs. change (2 * P0v + 2)%nat with Pv. fold rzp re. fold s1 n1. rewrite Erm. fold G. rewrite Esk.
    rewrite trailRuns_den, train_runs. unfold lin3e212_merge.trainS. rewrite Nat2N.id. exact (Mrun l0 Bs).
  - replace (g + 2 - 2)%N with g by (clear - i re rzp s1; lia). exact Gap.
  - exists vs. exists g. exists p. exists rest. exists Rt. exists cf'. split; [exact Run|]. split;[exact Lv|]. split;[exact Rear|].
    unfold TrL, TrS, InvS. cbn [runsT runsL].
    replace (a + 2 - 4)%nat with (a - 2)%nat by (clear - i re rzp s1; lia). replace (a + 2 - 2)%nat with a by (clear - i re rzp s1; lia).
    replace (i0K ka + a)%nat with (i + 2)%nat by (unfold i; (clear - Ha i re s1; lia)).
    fold rzp re in HI'.
    pose proof (nextRs_eq P0v (hK ka) (clK ka) cr (rzT ka i m) true (hl_K ka Hk)) as EN.
    change (2 * P0v + 2)%nat with Pv in EN. 
    assert (HTm : TrG Pv (hK ka) (clK ka) cr (rzT ka i m)) by (rewrite <- (firstn_rzT ka i (S m) m ltac:(clear;lia)); exact HTp).
    specialize (EN HTm). rewrite (nx_grow ka Hk i m ltac:((clear - Hm i; lia)) He1), (rzT_last ka i m ltac:((clear - Hm i; lia))) in EN.
    unfold re in HI'. rewrite Elast in HI'. unfold rzp in HI'. rewrite (firstn_rzT ka i (S m) m ltac:(clear;lia)) in HI'. rewrite <- EN in HI'.
    assert (E6 : L6K ka = (6 * LpN Pv)%N) by (rewrite <- lin3e0_fastphi.LpF_eq; reflexivity).
    rewrite E6. exact HI'.
Qed.
End MS.
End lin3xu9_hstep.

Module lin3ya5_lift.
(* The fourth merge falls into its shorter child, the gap `produced` behind it.  X = 4^PK, A = the merge's deficit, b = the side the register will stand on (true: K1, false: KE).
   produced_sharp : produced >= 4096/15 X^2 cells (lin3w45_room.produced_room has 256 X^2).
   sideBand b     : 352 X < 15 A, and 15 A < 460 X (K1), < 400 X (KE), or 472 X < 15 A <= 480 X (either side; one more dropped marker). base_dropsB : the visit, strips 0 and 1, the word paid from side b. *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e525_tick
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok
 lin3e212_merge lin3e213_pair lin3e448_cross lin3e701_range lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget lin3e17_ret lin3d40_bridge
 lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base lin3e93_sweep lin3e775_clock
 lin3e775_finish lin3xh4_merge lin3xt9_core lin3e774_land lin3e775_base lin3e775_law lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu9_res lin3xu9_cast
 lin3xu9_mark lin3xu9_visit lin3xu9_price lin3ya5_price lin3e92_crossz lin3e221_blocks lin3e92_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation produced := lin3e222_pair.produced.
Local Opaque KR lin3e570_row.rowIn.
Theorem produced_sharp ka i t : (3<=ka)%nat -> lin3e221_full.mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 4096*(scale (PK ka)*scale (PK ka))<=15*Z.of_nat (produced ka i t).
Proof.
 intros K ((V & C) & Vh & _) (V4 & D4).
 pose proof (lin3e222_pair.computed_gap ka i t K (conj V C) (conj V4 D4)) as W. unfold lin3e222_guard.cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V. change (2+S t)%nat with (S (2+t)) in *.
 assert (X2:expOK (i+2) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (unfold expOK,valOK in *;lia).
 destruct (remT_range ka K (i+2) (S (2+t)) ltac:(lia) X2 C) as (R2 & _).
 destruct (remT_range ka K (i+4) (S (2+t)) ltac:(lia) X4 D4) as (R4 & _).
 pose proof (lin3w58_rest.gap_sharp ka K) as GS. cbv zeta in GS.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) in W by (unfold c;ring).
 unfold lin3e774_residue.scale. unfold RloN in R2,R4.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia) ltac:(lia)) as A0. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (PK ka))) ltac:(lia) ltac:(lia)) as A1.
 assert (X0:0<=x) by lia. assert (Y0:0<=y) by lia. pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ A0) X0). lia.
Qed.
Definition quadGap ka w : Prop := 4096*(scale (PK ka)*scale (PK ka))<=15*Z.of_nat w /\ Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Theorem produced_gap ka i t : (3<=ka)%nat -> lin3e221_full.mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) -> quadGap ka (produced ka i t).
Proof.
 intros K M E. split;[exact (produced_sharp ka i t K M E)|]. destruct (lin3f14_gap.cycle_band ka i t K M E) as ((_ & U) & R). split;[|exact R].
 pose proof (lin3xu9_lift.upper_square ka K) as Up. rewrite (p4_eq (PK ka)) in U. fold (scale (PK ka)) in U.
 assert (0<=scale (PK ka)*scale (PK ka)) by (pose proof (scale_pos (PK ka));apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Definition sideBand (b:bool) (X c:Z) : Prop := 352*X<15*c<=480*X /\ (15*c<sideTop b*X \/ 472*X<15*c).
(* what stands behind the head hd: the markers vs, the gap g, the word paid from side b *)
Definition dropsRearB ka (b:bool) := lin3xv3_num.dropsRearG (wordPriceB ka b) ka.
Theorem rear_side ka b vs g p rest R Rr : lin3xv3_num.dropsRearR ka vs g p rest R Rr -> dropsRearB ka b vs g p rest R Rr.
Proof. intros (A & B & C & D & E & F & G). exact (conj A (conj B (conj C (conj D (conj E (conj F (price_side ka b p rest G))))))). Qed.
Definition dropEndB ka b := lin3xu9_lift.dropEndG (dropsRearB ka b) ka.
Theorem pay_side ka b x j w : (3<=ka)%nat -> (j<=1)%nat -> onStrip (PK ka) j x -> (j=0%nat -> 15*chargeAt (PK ka) x<=472*scale (PK ka)) -> sideBand b (scale (PK ka)) (chargeAt (PK ka) x) -> quadGap ka w ->
 forall ws q n T v i m,fallsTo (PK ka) j x ws q n T v -> -T<=8*scale (PK ka) -> bill q n T true (T+scale (S q)) i m -> 0<=shortCost q n T<=Z.of_nat w-4 /\ wordPriceB ka b (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros K J Str J0 (_ & Side) (W & Wh & W4) ws q n T v i m Fl T8 Bi. destruct (lin3xu9_lift.size_nums ka K) as (Big & XB & PX & Y & _ & PZ).
 pose proof Fl as (_ & _ & _ & N & Sum & Tn & _).
 refine (payB_of_bill ka b q n T i m w ltac:(lia) ltac:(unfold lin3e774_residue.marginSize in Tn;lia) Bi _ Y Wh W4). destruct j as [|j].
 - apply (bill_first ka b x ws q n T v w Fl T8);[|exact PZ|exact XB|exact PX|exact W]. destruct Side as [S|S];[exact S|specialize (J0 eq_refl);exfalso;lia].
 - exact (bill_later ka b x j ws q n T v w ltac:(lia) Str Fl T8 XB PX W).
Qed.
Lemma quad_size ka w : (3<=ka)%nat -> quadGap ka w -> (4100<=w)%nat.
Proof. intros K (W & _). destruct (lin3xu9_lift.size_nums ka K) as (_ & XB & _ & _ & XX & _). lia. Qed.
Theorem base_dropsB ka b i t : (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t -> sideBand b (scale (PK ka)) (deficit ka i (2+t)) ->
 forall l w R,quadGap ka w -> exists j,(j<=1)%nat /\ dropEndB ka b j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data Bd l w R W. destruct (lin3xu9_lift.size_nums ka K) as (Big & _).
 destruct (lin3xu9_lift.strip_two (PK ka) (remT ka i (2+t)) ltac:(lia) (proj1 Bd)) as (j & J & St & J0). exists j. split;[exact J|].
 exact (lin3xu9_lift.base_ends _ ka i t j w K V Data J St (proj2 (proj1 Bd)) (quad_size ka w K W) (pay_side ka b _ j w K J St J0 Bd W) l R).
Qed.
End lin3ya5_lift.

Module lin3ya5_route.
(* The reading behind the fourth merge's shorter child, once over lin3xt6_route.Route: any origin, any route (head digit rt_x = 1 or 0), either parity of the last turn.
   The word is priced from the side the route's register stands on, sideR RT u = lastSide (rt_f RT) u.  Exit quadP: KV, digit rt_x, residue 3, size quadW; the number of markers does not enter.
   quad_route : any whole trail;  quad_land : the trail of a MergeFour stop. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3xu9_route.
Local Open Scope nat_scope.
Local Notation dropsRearB := lin3ya5_lift.dropsRearB.
Local Notation olderRuns := lin3f01_enter.olderRuns.
Local Notation lastSide := lin3e709_walk.lastSide.
Local Opaque trailIndex measured previousGaps.
Definition sideR {o n} (RT:Route o n) u : bool := lastSide (rt_f RT) u.
Definition quadW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+4*PK (level n)+12+(if sideR RT u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition quadP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (quadW RT u t) 3 e.
Theorem quad_route o n (RT:Route o n) Fb h a t v vs g p rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> dropsRearB ka (sideR RT u) vs g p rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (quadP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv (Pj & Pl & Bvs & Bg & Rg & HR & Wp) RP RN.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3ya5_walk.older_walkB (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v vs p _ g rest G0 d0 Pj Pl X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bvs Bg Rg Wp RP RN D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold quadP,quadW,sideR. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+4*PK ka+12+(if lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Theorem quad_land o n (RT:Route o n) Fb Q v vs g p rest G0 R Rr :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S (S (S k))) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeFour -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> dropsRearB ka (sideR RT u) vs g p rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a (S (S d)) v (trailRuns (vs++[g]) R) (quadP RT u (S (S d))) Rr.
Proof.
 intros ka k j d h a u L Room2 Test U4 Pay Bv Rear RP RN. pose proof Test as (_ & _ & _ & En & NoPay).
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line o n Q L) (j+6) (S (S d)) ltac:(clear;lia)) as V2.
 destruct (lin3x07_fser.series_liftO o n Q v L Room2 En NoPay V2 Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
 cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
 pose proof (count_smallO o n) as Cs. fold ka in Cs.
 exact (quad_route o n RT Fb h a (S (S d)) v vs g p rest G0 R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear RP RN).
Qed.
End lin3ya5_route.
