(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e108_to_xv8_fall
 e112_to_e216_room e121_to_e202_path e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e26_to_e34_link e270_to_e615_leaf
 e326_to_e326_convert e331_to_e709_stage e33_to_e108_tow e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e448_to_e450_trail e450_to_xw2_fold e494_to_h10_route e702_to_xd9_head e708_to_v21_tight e74_to_e96_ind e772_bounds_to_bounds e774_to_e775_base
 e774_to_xu9_res e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi ex4_to_xp0_read f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep
 r2_to_r6_sym r_to_t_count v07_to_xw2_touch w58_to_xw2_room xv3_to_ya5_walk xw8_to_xx5_room.
From L3 Require lin3xw6b_core lin3xx5_rest.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation produced := lin3e222_pair.produced.

Module lin3xu9_route.
(* The reading behind a cascade or a short merge, once over lin3xt6_route.Route.  Behind the last whole head v stand the dropped markers vs (any number, none allowed), a gap g and the frozen word WOv(p+1), p = 2PK+2-length vs.
   drops_route: any trail whose series is whole (lin3f11_walk.seriesW), any origin, any route, either parity of the last turn.  The exit `dropsP` (K1, head digit 1 - rt_x, residue 3, size dropsW) does not mention the number of markers.
*)
Import lin3e221_loop lin3r_rules lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e93_sweep lin3e709_walk lin3e707_token
 lin3e223_place lin3e20_zone lin3e714_reserve lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Definition dropsW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(2*PK (level n)+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1).
Definition dropsP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (dropsW RT u t) 3 e.
(* what stands behind the head *)
Notation dropsRear := lin3xv3_num.dropsRearR.
Theorem drops_route o n (RT:Route o n) Fb h a t v vs g p rest R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> dropsRear ka vs g p rest R Rr ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (dropsP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv (Pj & Pl & Bvs & Bg & Rg & HR & Wp).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3ya5_walk.drops_walkB (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v vs p _ g rest d0 Pj Pl X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bvs Bg Rg (lin3ya5_price.price_side ka _ p rest Wp) D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold dropsP,dropsW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+(2*PK ka+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
End lin3xu9_route.

Module lin3xu9_lift.
(* The cascade at a stop's merge (pair two).  X = 4^PK, A = the merge's deficit.
   fam_base  : the stop's residue (goodE) holds for every seed of the cascade.
   base_drops: 352 X < 15 A <= 480 X, one theorem: strip 0 (to 472) leaves one marker, strip 1 (472..480) two, then the gap and the word WOv(2PK+3) or WOv(2PK+2). *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e525_tick lin3e774_residue lin3e775_seed
 lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range
 lin3e775_bill lin3e775_walk lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3v04_base lin3e93_sweep
 lin3xt9_core lin3e775_base lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit lin3xu9_price lin3xv3_num lin3ya5_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Opaque KR.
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
 pose proof Slot as [_ C].
 set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq.
 assert (Hv:6*Z.of_N (LpN P)+2<=KR P-3*x+6) by (unfold chargeAt in Hi;(clear - EK Ep Hi LA Mod P Pe h; lia)).
 assert (Jp:(P0K ka+1<=P-j)%nat).
 { pose proof Str as [Top _]. destruct (Nat.le_gt_cases (P0K ka+1) (P-j)) as [Q|Q];[exact Q|exfalso].
   assert (J2:(2<=j)%nat) by (pose proof (Nat2Z.is_nonneg 0);assert ((3<=P0K ka)%nat) by (clear - Big P Pe h; lia);(clear - Big P Pe Q h;lia)).
   destruct j as [|[|j]];[(clear - J2;lia)|(clear - J2;lia)|]. cbn [raise] in Top. pose proof (raise_nonneg j (P-1-1)) as Rn.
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
 intros B H. destruct (Z_le_gt_dec (15*chargeAt P x) (472*scale P)) as [A|A];[exists 0%nat|exists 1%nat];(split;[lia|]);(split;[|lia]);unfold onStrip,lowStart;cbn [raise];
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
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e17_law
 lin3t_round lin3e20_asc lin3e24_end lin3e24_law lin3e35_hcr lin3e35_kap lin3e35_wok lin3e35_cst lin3e40_w4 lin3e774_residue lin3e775_bill lin3e775_drop
 lin3e775_base lin3v04_land lin3e108_end lin3e772_index lin3xd9_head lin3e93_sweep lin3e775_seed lin3e38_sz lin3xu2_fall lin3xu2_core lin3xu9_res lin3xu9_mark
 lin3xu9_visit lin3xu9_price lin3xv3_num lin3xv3_price lin3ya5_price.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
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
 pose proof (fun l rr => lin3e15_inst.e9_unit q ltac:(lia) f 2 g0 (6*LpN P) l rr (fresh_le (S q)) Hb1 HL Hge) as U. cbv zeta in U.
 set (rr0:=(g0-bOf (S q) f)%N) in *.
 destruct (U 0inf 0inf) as (Hs' & _ & EU & EO & _).
 set (s':=exS q rr0) in *. set (n':=exN q rr0) in *.
 pose proof (KR_UKg q ltac:((clear - B; lia))) as EKR.
 set (G2:=(6*LpN P-4)%N).
 assert (EA:lowAim q s' G2=lowStart P x+2*scale (S P)).
 { pose proof (regP ka K) as Rg. fold P in Rg. pose proof (UKg_C P) as UC. rewrite (UoN_R P Rg),(KdC_R P Rg) in UC.
   pose proof (UKg_gen q ltac:(lia)) as UK0. change (lin3e9_inv.kap q) with (kapG 3 q) in UK0.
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
 destruct (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4. set (h:=hK ka) in *.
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
 destruct (drop_walk (wordPriceR ka) ka _ (S i) ws q1 n1 T v w R ltac:(fold P;(clear - I2 Pe;lia)) ltac:(fold P;(clear - I2 Pe Hn Sum;lia)) Hn Nl ltac:(unfold lin3e774_residue.marginSize in Tn;(clear - Tn;lia)) T8 Tm V6 Upq ltac:(fold P;(clear - Lo Up;lia)) ltac:(fold P;(clear - AB;lia)) W41 Pay1 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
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
Import lin3r_rules lin3k_phi lin3b1_jump lin3e9_unit lin3e9_inv lin3e16_turn lin3e18_geo lin3e18_inv lin3e20_zone lin3e26_step lin3e26_chk lin3e33_trunc
 lin3e35_hcr lin3e36_res lin3e21_res lin3e36_deb lin3e36_resK lin3e83_law lin3e35_cst lin3e35_wok lin3e92_crossz lin3e30_gen lin3e35_size lin3e37_lean
 lin3e92_inv lin3e94_reg lin3e94_trunc lin3e108_end lin3e108_l1 lin3e108_l1s lin3e35_kap lin3e0_fastphi lin3e774_residue lin3e772_index lin3f01_enter
 lin3xd9_head lin3xu2_core lin3xu9_high lin3xv3_num.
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
  assert (ERe : reOf cr (remT ka i (m + 2)) = x).
  { rewrite (remT_re ka Hk i (m + 2) ltac:(lia) He2). unfold x. f_equal. lia. }
  set (d := UKg Pv - x).
  destruct (scaleP ka Hk) as (q & Eq & H & H3 & B).
  destruct (high_room ka x Hk Lo Up) as (HRg & Dlo & Hd0).
  replace (Pv - 1)%nat with q in HRg, Hd0 by lia. fold d in HRg, Dlo, Hd0.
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
  { rewrite (firstn_rzT ka i (S m) m ltac:(clear;lia)). apply rzT_last. lia. }
  assert (Hcap' : 1021 * vv cr (last (firstn m (rzT ka i (S m))) 0) <= 255 * (AP Pv + 1) + cr).
  { rewrite Elast. apply (cap26_closed ka Hk i (m + 1) ltac:(clear - Hm i;lia) He1). replace (S (m + 1)) with (m + 2)%nat by lia. exact Hcap. }
  assert (Esk : skipn (S m) (rzT ka i (S m)) = []) by (apply skipn_all2; rewrite rzT_len; lia).
  set (rzp := firstn m (rzT ka i (S m))) in *.
  assert (HTp : TrG Pv (hK ka) (clK ka) cr rzp) by (apply TrG_firstn; exact HT).
  pose proof (last_gap P0v (hK ka) (clK ka) (hl_K ka Hk) (wok_K ka Hk) cr (res_K ka Hk) HP0 (hcr0_K ka Hk) _ m HT Hm Hcap') as Xg. cbv zeta in Xg.
  change (2 * P0v + 2)%nat with Pv in Xg. fold rzp in Xg. rewrite Erm, ERe in Xg. pose proof (hcr0_K ka Hk) as Hcr0.
  set (re := reOf cr (last rzp 0)) in *. set (s1 := exS Pv (Z.to_N re)) in *. set (n1 := exN Pv (Z.to_N re)).
  set (G := Z.to_N (KR Pv - 3 * remT ka i (m + 2))) in *. destruct Xg as (Hs1 & Hb & EG & _).
  assert (Ed : UKg Pv - Z.of_N (G - bOf (S Pv) s1) = d) by (rewrite EG; reflexivity).
  assert (ExU : UKg Pv - d = x) by (unfold d; ring).
  destruct (high_drops ka d s1 n1 G i0 w Rr Hk ltac:(rewrite ExU;exact Mod) ltac:(rewrite ExU;exact Lo) ltac:(rewrite ExU;exact Up) I2 ltac:(rewrite ExU;exact Str) Hs1 Hb Ed
    ltac:(replace (Pv - 1)%nat with q by (clear - B Eq i re rzp s1; lia); exact HLK) ltac:(replace (Pv - 1)%nat with q by (clear - B Eq i re rzp s1; lia); exact Hd0) W) as (vs & g & p & rest & Rt & blk & Lv & Rear & Gb & Gap & Mrun).
  destruct (e33_run P0v (hK ka) (clK ka) c1v kpv kcv (hl_K ka Hk) (wok_K ka Hk) cr (hcr_K ka Hk kcv (debc_K ka Hk)) (res_K ka Hk)
              (hu_K ka Hk) HP0 (debB_K ka Hk) Hcr0
              _ _ _ _ _ _ _ _ lb _ _ _ _ _ cf m blk (g+2)%N Rt
              (6 * LpN Pv)%N (trailRuns (vs++[g]) Rt) HRes HI Hm Hcap') as (cf' & Run & HI' & _).
  - exact Gb.
  - clear;lia.
  - intros l0 Bs _. change (2 * P0v + 2)%nat with Pv. fold rzp re. fold s1 n1. rewrite Erm. fold G. rewrite Esk.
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

Module lin3xu9_site.
(* The arrival at MergeTwo allows any number of dropped markers. *)
Import lin3r_rules lin3r_round lin3b1_jump lin3e93_sweep lin3e223_place lin3e223_token lin3e227_relay lin3e35_kap lin3e83_law lin3e92_inv lin3e36_res
 lin3e36_resK.
Local Open Scope nat_scope.
Local Opaque upperP.
Lemma gap_two ka i0 t0 j d s x : 3<=ka -> lin3e221_blocks.enables ka j d -> j=nextEight i0 -> d=twoExtra t0 -> lin3e224_rear.carryData ka i0 t0 s x -> lin3e223_cycle.gates ka i0 t0 ->
 (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat (lowerGap ka j d (bigToken s x)))%Z -> lin3xu9_lift.gapSize ka (lowerGap ka j d (bigToken s x)).
Proof.
 intros K One -> -> C A Bound. set (j:=nextEight i0) in *. set (d:=twoExtra t0) in *. set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 pose proof (lin3f16_price.enabled_rem ka j d K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA.
 pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq.
 split;[split;[exact Bound|]|].
   - unfold w,lowerGap. unfold w,lowerGap in Bound.
     lia.
   - assert (Ew:(Z.of_nat w=Z.of_N (bigToken s x)-2+(1-8*Z.of_N (LpN (PK ka))+3*Z.of_nat (PK ka)+lin3e92_inv.remT ka j (2+d))*4)%Z).
     { unfold w,lowerGap. unfold w,lowerGap in Bound. lia. }
     rewrite Ew,Z.mod_add by lia. exact T3.
Qed.
Local Open Scope Z_scope.
Theorem merge_window k i t :
  let X := 4^Z.of_nat (PK k) in
  (3<=k)%nat -> expOK i (2+t) -> lin3e221_blocks.enables k i t ->
  11*2^pK k <= 75*Yq k i (2+t) ->
  352*X < 15*lin3e701_range.deficit k i (2+t) <= 480*X.
Proof.
  intros X K E [_ C] L. assert (J : (2<=2+t)%nat) by lia.
  apply (proj1 (lin3e134_tok.Price.token_tests k i _ K J E)) in C. unfold X. split.
  - apply Z.nle_gt. rewrite (lin3e134_tok.Price.full_or_short _ _ _ K J E). lia.
  - destruct (lin3e134_tok.Price.compare_price _ _ _ K J E) as (B & Hi & _).
    pose proof (Hi 5 1 ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3xu9_site.

Module lin3xx5_far.
(* The cells behind the stop's short word, exactly, and how close they can come to a rung cut.  Pure integers, no level.
   a = 2^pK, X = 16 a^4, m = the pair's amount = t0 o (t0 = 2^s, o odd), a = 8 t0 al (2^(s+3) divides a), Y6 = N4 m, 5 Y6 < a.
   rest_exact : 60 r = 61440 X^2 - 1920 X - 2400 a - 6400 u - 360 P - 1820 + 1021 B m (1025 - 33456000 X),  B = Bp a.
   far_cut    : for need = (128 U X^2 - 8)/3 + delta, d = need - r and any cut c L with 3 L = 8 t0 be - 1:
                |180 (d - c L) - 3 S - 60 c| >= 4 t0,  S = 6400 u + 360 P + 1660 + 60 delta  (2-adic: the odd part 3*1021*1025*o survives).
   far_zero   : |d| >= X once t0 >= 8 (the a^4-part of d is X G with G = 512 t0 (odd + 2 W)). *)
Import lin3xx5_rest.
Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Lemma abs_ge t q : 1<=Z.abs q -> Z.abs t<=Z.abs (t*q).
Proof. intro H. rewrite Z.abs_mul. assert (0<=Z.abs t) by lia. nia. Qed.
Lemma odd_ab k W n : n mod 2=1 -> 1<=Z.abs (n*(2*k+1)+2*W).
Proof. intro N. pose proof (Z.div_mod n 2 ltac:(lia)). rewrite N in H. lia. Qed.
Lemma bp_bound a : 1<=a -> 0<=Bp a<=40320*(a*a*a).
Proof.
 intro A. unfold Bp. assert (A3:a*a<=a*a*a) by nia. assert (A4:a<=a*a) by nia. lia.
Qed.
Section Far.
Variables a X P u m t0 o j al U de w c r : Z.
Hypothesis HX : X=16*(a*a*a*a).
Hypothesis Hw : 60*w=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(u*X)-2400*a-6400*u-1164.
Hypothesis Hc : 15*c=Bp a*(N4*m)-480*a-1280*u-292.
Hypothesis Hr : 15*r=15*w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76).
Lemma rest_exact : 60*r=61440*(X*X)-1920*X-2400*a-6400*u-360*P-1820+1021*Bp a*m*(1025-33456000*X).
Proof.
 replace (60*r) with (4*(15*r)) by ring. rewrite Hr.
 replace (4*(15*w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76))) with (60*w-360*P-960-128*X*(15*c)+45056*(X*X)+304) by ring.
 rewrite Hw,Hc. ring.
Qed.
Hypothesis Hm : m=t0*o.
Hypothesis Ho : o=2*j+1.
Hypothesis Ha : a=8*t0*al.
Definition dN (need:Z) := need-r.
Hypothesis T0 : 0<=t0.
Theorem far_cut need L be cc : 3*need=128*U*(X*X)-8+3*de -> 3*L=8*t0*be-1 ->
 4*t0<=Z.abs (180*(dN need-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc).
Proof.
 intros Hn HL. pose proof rest_exact as RE. unfold dN.
 set (W:=-3*1021*1025*t0*o*80*al*(480*(a*a)+24*a-1)+3*1021*33456000*16*t0*o*Bp a*al*(a*a*a)+3*(2560*U-61440)*256*al*(a*a*a*a*a*a*a)
   +5760*16*al*(a*a*a)+7200*al-60*cc*be).
 assert (E:180*(need-r-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc=4*t0*(3*1021*1025*o+2*W)).
 { assert (E1:180*(need-r-cc*L)=60*(3*need)-3*(60*r)-60*cc*(3*L)) by ring. rewrite E1,Hn,HL,RE. clear E1.
   unfold W. clear -HX Hm Ha. rewrite HX,Hm. unfold Bp. rewrite Ha. ring. }
 rewrite E,Ho. replace (Z.abs (4*t0)) with (4*t0) in |- * by (symmetry;apply Z.abs_eq;(clear - T0; lia)).
 pose proof (abs_ge (4*t0) _ (odd_ab j W (3*1021*1025) eq_refl)) as A. rewrite Z.abs_eq in A by (clear - T0; lia). exact A.
Qed.
Hypothesis T8 : 8<=t0.
Hypothesis Al : 1<=al.
Hypothesis Hsz : 5*(N4*m)<a.
Hypothesis M0 : 0<=m.
Theorem far_zero need : 1024<=a -> 3*need=128*U*(X*X)-8+3*de -> 0<=U<=4 -> Z.abs (6400*u+360*P+1660+60*de)<=a ->
 X<=Z.abs (dN need).
Proof.
 intros AB Hn Hu Hs. pose proof rest_exact as RE. unfold dN.
 assert (A1:1<=a) by (rewrite Ha;clear -T8 Al;nia).
 set (W:=1021*20910000*t0*o*al*(480*(a*a)+24*a-1)+(320*U-7680)*al*(a*a*a)).
 set (G:=(2560*U-61440)*16*(a*a*a*a)+1021*33456000*Bp a*m).
 assert (EG:G=512*t0*(-1021*261375*o+2*W)).
 { unfold G,W. clear -Hm Ha. rewrite Hm. unfold Bp. replace (a*a*a*a) with (a*(a*a*a)) by ring. rewrite Ha. ring. }
 assert (GB:512*t0<=Z.abs G).
 { rewrite EG,Ho. pose proof (abs_ge (512*t0) _ (odd_ab j W (-1021*261375) eq_refl)) as A. rewrite Z.abs_eq in A by (clear - AB Al HX Ha Hc Hm Ho Hr Hw RE;lia). exact A. }
 assert (E:60*(need-r)=X*G-1021*1025*Bp a*m+1920*X+2400*a+(6400*u+360*P+1660+60*de)).
 { assert (E1:60*(need-r)=20*(3*need)-60*r) by ring. rewrite E1,Hn,RE. unfold G. clear -HX. rewrite HX. ring. }
 pose proof (bp_bound a A1) as B0.
 assert (Q1:Bp a*m<=40320*(a*a*a)*m) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Q2:(a*a*a)*(5*(N4*m))<=(a*a*a)*a) by (apply Z.mul_le_mono_nonneg_l;[clear -A1;nia|lia]).
 assert (Q3:0<=Bp a*m) by (apply Z.mul_nonneg_nonneg;lia).
 assert (X0:0<=X) by (rewrite HX;clear -A1;nia).
 assert (XG:X*(512*t0)<=X*Z.abs G) by (apply Z.mul_le_mono_nonneg_l;(clear - G GB X0;lia)).
 assert (X8:X*4096<=X*(512*t0)) by (apply Z.mul_le_mono_nonneg_l;(first [clear - T8 X0; lia | clear - X0; lia | clear - T8; lia | lia])).
 assert (Xa:2400*a+a<=X) by (rewrite HX;clear -AB;assert (a*1024<=a*(a*a*a)) by (apply Z.mul_le_mono_nonneg_l;nia);nia).
 assert (AX:Z.abs (X*G)=X*Z.abs G) by (rewrite Z.abs_mul;f_equal;apply Z.abs_eq;lia).
 replace (a*a*a*a) with ((a*a*a)*a) in HX by ring.
 replace (40320*(a*a*a)*m) with (40320*((a*a*a)*m)) in Q1 by ring.
 replace ((a*a*a)*(5*(N4*m))) with (5*N4*((a*a*a)*m)) in Q2 by ring.
 replace (1021*1025*Bp a*m) with (1021*1025*(Bp a*m)) in E by ring.
 clear -E Q1 Q2 Q3 XG X8 Xa AX HX Hs X0.
 generalize dependent (X*Z.abs G). generalize dependent (X*G). generalize dependent (Bp a*m). generalize dependent (a*a*a*m). intros. clear - AX E HX Hs Q1 Q2 Q3 X8 XG Xa;lia.
Qed.
End Far.
End lin3xx5_far.

Module lin3ya5_lift.
(* The fourth merge falls into its shorter child, the gap `produced` behind it.  X = 4^PK, A = the merge's deficit, b = the side the register will stand on (true: K1, false: KE).
   produced_sharp : produced >= 4096/15 X^2 cells.
   sideBand b     : 352 X < 15 A, and 15 A < 460 X (K1), < 400 X (KE), or 472 X < 15 A <= 480 X (either side; one more dropped marker). base_dropsB : the visit, strips 0 and 1, the word paid from side b. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e9_inv lin3e774_residue lin3e772_index lin3e35_kap lin3e448_cross lin3e701_range lin3e775_bill lin3e775_walk
 lin3e37_lean lin3e223_place lin3e35_cst lin3e93_sweep lin3xu2_core lin3ya5_price lin3e92_crossz lin3e221_blocks lin3e92_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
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
 pose proof (lin3f14_gap.gap_sharp ka K) as GS. cbv zeta in GS.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) in W by (unfold c;ring).
 unfold lin3e774_residue.scale. unfold RloN in R2,R4.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia) ltac:(lia)) as A0.
 assert (X0:0<=x) by lia. pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ A0) X0). lia.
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

Module lin3xx5_walk.
(* from the finished trail through both frozen words under lin3xx5_room.rungOKm (margin rungMarg). *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e709_walk lin3e707_token lin3e20_zone lin3e714_reserve lin3f10_guard lin3i03_meter lin3e105_skel lin3f11_walk
 lin3e51_wakef lin3e223_place lin3e93_sweep lin3xt6_core lin3xw2_walk lin3xx5_room.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Notation seriesW := lin3f11_walk.seriesW.
Theorem rung_walkm r k x f w0 t u n v os g rest G0 d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 -> lin3xx5_room.rungOKm k (lastSide f u) rest -> lin3f15_child.rearPrice k G0 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+4*PK k+12+(if lastSide f u then 0 else 1) /\
  margin (r+1) (p4 (upperP k)) KV x q (rN (N.of_nat G0-bneed (2*PK k+3))) e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (2*PK k+3) *> [S0]^^rest *> den (lin3f01_enter.olderRuns k G0 Rr) 0inf ->
    den (runsL k os (trailRuns ([]++[g]) R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bg Res RO RP D0.
 destruct (lin3h96_series.scales k u K (conj U4 Ub)) as ((Big & B1 & B2) & PKe & _ & Mu & Mu4 & Sq & Mv & Cl).
 destruct (lin3xw2_walk.to_word r k x f w0 t u n v [] (2*PK k+2) os g d0 ltac:(cbn [length];lia) ltac:(lia) X01 Xf R0 R1 K Ser (conj U4 Ub) (conj N1 Tb) T8 (conj W0l W0h) Bv (Forall_nil _) Bg Res D0)
  as (qe & o1 & l1 & e1 & S1 & Qe & Me & Eq). cbv zeta in Qe,Me. cbn [length] in Qe. set (b:=lastSide f u) in *.
 assert (B3:(if b then 0 else 1-x)<=1) by (destruct b;(clear;lia)).
 destruct (lin3xx5_room.rung_readm (r+1) k b x qe e1 rest G0 X01 (proj1 R1) K RO RP ltac:(lia) ltac:(lia) Me) as (o2 & l2 & a & S2 & Ma & Tp2).
 exists (qe+2*(2*PK k+2)+6+(if b then 1-x else 1)). do 2 eexists. exists a. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|].
 split;[clear -Qe X01;destruct b;lia|]. split;[exact Ma|].
 intros R Rr HR. cbv beta. rewrite (Eq R),HR,Tp2,lin3f01_enter.older_runs. reflexivity.
Qed.
End lin3xx5_walk.

Module lin3ya5_route.
(* In a four-pair stop the older word follows the shorter child.
   A direct payment and the exceptional rung give the same exit. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3f01_enter lin3e93_sweep
 lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3e714_reserve lin3e51_wakef lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Local Notation olderRuns := lin3f01_enter.olderRuns.
Local Notation lastSide := lin3e709_walk.lastSide.
Definition sideR {o n} (RT:Route o n) u : bool := lastSide (rt_f RT) u.
Definition quadW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+4*PK (level n)+12+(if sideR RT u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition quadP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (quadW RT u t) 3 e.
Definition rungRearm ka (b:bool) (g:N) rest (R Rr:list run) : Prop :=
 (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (2*PK ka+3) *> [S0]^^rest *> den Rr 0inf /\ lin3xx5_room.rungOKm ka b rest.
Definition rearAnym ka (b:bool) (vs:list N) (g:N) p rest (R Rr:list run) : Prop :=
 lin3ya5_lift.dropsRearB ka b vs g p rest R Rr \/ (vs=[] /\ p=2*PK ka+2 /\ rungRearm ka b g rest R Rr).
Theorem quad_route o n (RT:Route o n) Fb h a t v vs g p rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> rearAnym ka (sideR RT u) vs g p rest R (olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (quadP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv Rear RP RN.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct Rear as [(Pj & Pl & Bvs & Bg & Rg & HR & Wp)|(-> & _ & Bg & Rg & HR & Ro)];
 [ destruct (lin3ya5_walk.older_walkB (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v vs p _ g rest G0 d0 Pj Pl X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bvs Bg Rg Wp RP RN D0)
       as (w & obj & len & e & Step & W & M & Eq)
 | destruct (lin3xx5_walk.rung_walkm (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v _ g rest G0 d0 X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bg Rg Ro RP D0)
       as (w & obj & len & e & Step & W & M & Eq);rewrite RN in M ].
 all: exists obj,len,e;split;[exact Step|];split;[|exact (Eq R Rr HR)].
 all: unfold quadP,quadW,sideR;fold ka;
   replace (rt_w RT+u*(PK ka+3)+t+4*PK ka+12+(if lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT) with w by lia;exact M.
Qed.
End lin3ya5_route.

Module lin3xx5_lift.
(* The fourth merge's shorter child with the exact gap. The hypothesis is on the exact pair (c, w) of deficit and gap.
   pay_rung : the word on a rung with the margin rungMarg (lin3xx5_room.rungOKm).   pay_bill : the word paid from side b, from billN (no band on c).
   base_exact : exactOK b c w for the merge's deficit c and any gap w (quadGap): the drop ends, the rear is lin3ya5_route.rearAnym. *)
(* The gap behind the merge, exactly: X = 4^PK, c = the merge's deficit, w = the gap; 15 E = 480 X c - 11264 X^2 - 76 is the short word's even value (lin3xu3_num.even_form at the lowest start).
   billN : E + 8 LpN b + 12 + 4^P0K <= w: the word is paid from side b (lin3ya5_price.billB at n = P).
   rungNx: r = w - 16 - 6 PK - E is on a rung of the ladder with margin rungMarg (lin3xx5_room.rungNm).
   exactOK: 352 X < 15 c <= 480 X and: lin3ya5_lift.sideBand, or billN, or rungNx. *)
Import lin3r_rules lin3b1_jump lin3b2_rle lin3e9_inv lin3e774_residue lin3e775_seed lin3e772_index lin3e38_sz lin3e35_kap lin3e35_wok lin3e212_merge
 lin3e448_cross lin3e701_range lin3e775_bill lin3e775_walk lin3e17_law lin3e35_cst lin3e93_sweep lin3xu2_seed lin3xu2_core lin3ya5_price lin3e221_blocks
 lin3e92_inv lin3xv3_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation sideBand := lin3ya5_lift.sideBand.
Local Notation quadGap := lin3ya5_lift.quadGap.
Definition rungN15 ka c w (r:Z) : Prop := let X:=scale (PK ka) in 15*r=15*Z.of_nat w-15*(6*Z.of_nat (PK ka)+16)-(480*(X*c)-11264*(X*X)-76).
Definition rungNx ka b c w : Prop := exists r,rungN15 ka c w r /\ 0<=r /\ lin3xx5_room.rungNm ka b r.
Definition billN ka (b:bool) c (w:nat) : Prop := let X:=scale (PK ka) in
 480*(X*c)-11264*(X*X)-76+40*(16*lin3xw2_room.unitB b*(X*X)-1)+15*(12+p4 (P0K ka))<=15*Z.of_nat w.
Definition exactOK ka b c w : Prop := let X:=scale (PK ka) in 352*X<15*c<=480*X /\ (15*c<sideTop b*X \/ 472*X<15*c \/ billN ka b c w \/ rungNx ka b c w).
Definition dropEndAnym ka b := lin3xu9_lift.dropEndG (lin3ya5_route.rearAnym ka b) ka.
Theorem pay_rung ka b x w : (3<=ka)%nat -> 24*scale (PK ka)<chargeAt (PK ka) x -> rungNx ka b (chargeAt (PK ka) x) w ->
 forall ws q n T v i m,fallsTo (PK ka) 0 x ws q n T v -> -T<=8*scale (PK ka) -> bill q n T true (T+scale (S q)) i m ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ (q+n+2=2*PK ka+2 /\ lin3xx5_room.rungOKm ka b (Z.to_nat (Z.of_nat w-4-shortCost q n T)))%nat.
Proof.
 intros K Lo (r & Er & R0 & Rn) ws q n T v i m Fl T8 Bi. set (P:=PK ka) in *. pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 destruct (fall_top P x ws q n T v ltac:(lia) Lo Fl) as (-> & ET & ->).
 pose proof (lin3v08_short.short_cost_form P T (lin3e39_sz.chP ka K)) as SF. pose proof (even_form P P T ltac:(lia)) as Ef.
 set (sc:=shortCost P P T) in *. set (E:=shortE P P T) in *.
 assert (Ex:15*E=480*(scale P*chargeAt P x)-11520*(scale P*scale P)+256*(scale P*scale P)-76) by (rewrite Ef,ET;ring).
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)).
 assert (Rr:r=Z.of_nat w-4-sc) by (unfold rungN15 in Er;cbv zeta in Er;fold P in Er;clear - Er Ex SF;lia). subst r.
 split;[lia|]. split;[lia|]. unfold lin3xx5_room.rungOKm,rest.
 rewrite Z2Nat.id by lia. exact Rn.
Qed.
Theorem pay_bill ka b x w : (3<=ka)%nat -> 24*scale (PK ka)<chargeAt (PK ka) x -> billN ka b (chargeAt (PK ka) x) w -> quadGap ka w ->
 forall ws q n T v i m,fallsTo (PK ka) 0 x ws q n T v -> -T<=8*scale (PK ka) -> bill q n T true (T+scale (S q)) i m ->
 0<=shortCost q n T<=Z.of_nat w-4 /\ wordPriceB ka b (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros K Lo Bn (W & Wh & W4) ws q n T v i m Fl T8 Bi. destruct (lin3xu9_lift.size_nums ka K) as (Big & _ & _ & Y & _). set (P:=PK ka) in *.
 destruct (fall_top P x ws q n T v ltac:(lia) Lo Fl) as (-> & ET & ->).
 refine (payB_of_bill ka b P P T i m w ltac:(lia) ltac:(lia) Bi _ Y Wh W4).
   pose proof (even_form P P T ltac:(lia)) as Ef.
   unfold billB. cbv zeta.
   set (L:=Z.of_N (LpN (if b then P+P+2-1 else P+P+2)%nat)).
   assert (HL:3*L=(if b then 16 else 64)*(scale P*scale P)-1).
   { unfold L. rewrite LpN_Z. fold (scale (S (if b then P+P+2-1 else P+P+2)%nat)). destruct b.
     - replace (S (P+P+2-1)) with (2+(P+P))%nat by (clear - Big; lia). rewrite !scale_add. change (scale 2) with 16. lia.
     - replace (S (P+P+2)) with (3+(P+P))%nat by lia. rewrite !scale_add. change (scale 3) with 64. lia. }
   unfold billN in Bn. cbv zeta in Bn. fold P in Bn. rewrite ET in Ef|-*. unfold lin3xw2_room.unitB in Bn.
   set (XX:=scale P*scale P) in *.
   assert (Ex:15*shortE P P (24*scale P-chargeAt P x)=480*(scale P*chargeAt P x)-11520*XX+256*XX-76) by (rewrite Ef;unfold XX;ring).
   clear Ef. destruct b;cbv iota in HL,Bn;(clear - Bn Ex HL; lia).
Qed.
Theorem base_exact ka b i t : (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 forall l w R,quadGap ka w -> exactOK ka b (deficit ka i (2+t)) w ->
 exists j,(j<=1)%nat /\ dropEndAnym ka b j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data l w R W (Bd & Cs).
 assert (Sd:sideBand b (scale (PK ka)) (deficit ka i (2+t)) \/ (sideTop b*scale (PK ka)<=15*deficit ka i (2+t)<=472*scale (PK ka) /\ (billN ka b (deficit ka i (2+t)) w \/ rungNx ka b (deficit ka i (2+t)) w))).
 { destruct (Z_lt_le_dec (15*deficit ka i (2+t)) (sideTop b*scale (PK ka))) as [S|S];[left;split;[exact Bd|left;exact S]|].
   destruct (Z_lt_le_dec (472*scale (PK ka)) (15*deficit ka i (2+t))) as [S2|S2];[left;split;[exact Bd|right;exact S2]|].
   right. split;[lia|]. destruct Cs as [C|[C|C]];[lia|lia|exact C]. }
 destruct Sd as [Sd|(Rg & Cs2)].
 { destruct (lin3ya5_lift.base_dropsB ka b i t K V Data Sd l w R W) as (j & J & hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & A4 & A5).
   exists j. split;[exact J|]. exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. exact (conj A1 (conj A2 (conj A3 (conj (or_introl A4) A5)))). }
   assert (Lo:24*scale (PK ka)<deficit ka i (2+t)) by (unfold sideTop in Rg;destruct b;lia). destruct (lin3xu9_lift.size_nums ka K) as (Big & _).
 assert (St:onStrip (PK ka) 0 (remT ka i (2+t))).
 { destruct (lin3xu9_lift.strip_two (PK ka) (remT ka i (2+t)) ltac:(lia) Bd) as (j & J & St & J0). destruct j as [|j];[exact St|exfalso]. destruct St as (St & _). unfold lowStart in St. cbn [raise] in St. replace (S (PK ka-1)) with (PK ka) in St by lia. rewrite scaleS in St.
   change (24*scale (PK ka)-chargeAt (PK ka) (remT ka i (2+t))) with (24*scale (PK ka)-deficit ka i (2+t)) in St. pose proof (raise_nonneg j (PK ka-1)). lia. }
 pose proof (fun Pr=>lin3xu9_lift.base_ends Pr ka i t 0 w K V Data ltac:(lia) St (proj2 Bd) (lin3ya5_lift.quad_size ka w K W)) as Go. exists 0%nat. split;[lia|].
 destruct Cs2 as [Bn|Rn].
 - destruct (Go (wordPriceB ka b) (pay_bill ka b _ w K Lo Bn W) l R) as (hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & A4 & A5).
   exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. exact (conj A1 (conj A2 (conj A3 (conj (or_introl A4) A5)))).
 - destruct (Go (fun p rest=>p=2*PK ka+2 /\ lin3xx5_room.rungOKm ka b rest)%nat (pay_rung ka b _ w K Lo Rn) l R) as (hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & (_ & _ & _ & G1 & G2 & Dn & Pp & Ro) & A5).
   exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. destruct vs;[|discriminate]. split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[|exact A5]. right. split;[reflexivity|]. split;[exact Pp|].
   unfold lin3ya5_route.rungRearm. split;[exact G1|]. split;[exact G2|]. split;[|exact Ro]. rewrite Dn,Pp. replace (S (2*PK ka+2)) with (2*PK ka+3)%nat by lia. reflexivity.
Qed.
End lin3xx5_lift.

Module lin3xx5_core.
(* The exact gap decides the short word.  a = 2^pK, X = 4^PK = 16 a^4, m = the pair's amount = 2^s o (o odd), Y6 = N4 m, c the merge's deficit, w the gap.
   exact_core : from the closed forms (lin3xx5_rest.produced_form, the deficit's form) and 2^(2 pK / 5) <= 2^s, 5 Y6 < 2^pK:
                lin3xx5_lift.exactOK: the side band of lin3ya5_lift, or the word is paid (billN), or the word lies on a rung with margin rungMarg (rungNx).
                d = need - rest: |d| >= X (lin3xx5_far.far_zero), and d stays (4 2^s - 3|S| - 60 c)/180 away from every cut c LpN w (far_cut).
   The exponent bound v_band works at both origins. *)
(* exponential beats the eighth power *)
Import lin3b1_jump lin3xx5_rest lin3xx5_far lin3xx5_room lin3xx5_lift.
Local Open Scope Z_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation scale := lin3e774_residue.scale.
Local Notation PK := lin3e35_kap.PK.
Local Notation P0K := lin3e35_kap.P0K.
Local Notation N4 := (1021*256*1021).
Lemma exp_poly n : 640<=n -> 2^38*n^8<=2^(2*n/5).
Proof.
 intro N. set (p:=Z.to_nat (n/5)).
 pose proof (lin3e707_cost.square_cost p (n^2) ltac:(unfold p;lia)
   ltac:(split;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;unfold p;lia])) as H.
 change (2^38) with 274877906944. change (n^8) with (n^(2*4)). rewrite Z.pow_mul_r by lia.
 refine (Z.le_trans _ _ _ H _). rewrite lin3e93_sweep.p4_eq. change 4 with (2^2).
 rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;unfold p;lia.
Qed.
Lemma odd_o k e : 0<e -> Z.odd (1479*lin3e83_law.cqK k*1021^e)=true.
Proof.
 intro E. rewrite !Z.odd_mul. rewrite Z.odd_pow by lia.
 unfold lin3e83_law.cqK,lin3e83_law.uK. destruct k as [|k].
 - reflexivity.
 - replace (4^Z.of_nat (S k)) with (2*(2*4^Z.of_nat k)) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   replace (87+30*(2*(2*4^Z.of_nat k))) with (1+2*(43+60*4^Z.of_nat k)) by ring. rewrite Z.odd_add_mul_2. reflexivity.
Qed.
(* At a date with i >= 4*d+8 the amount has exponent s = 4*i-6-8*d,
   hence s >= 8*d+26. Use the upper estimate 1021^d <= 2^(10*d)
   to bound pK in terms of s. *)
Lemma v_band k d s : (7<=k)%nat -> 0<=d -> 8*d+26<=s ->
 2^pK k<=7*(N4*((1479*lin3e83_law.cqK k*1021^d)*2^s)) -> 2*pK k/5<=s.
Proof.
 intros K D S0 M.
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. clear - H;lia. }
 assert (B2:1021^d<=2^(10*d)).
 { rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (B3:2^pK k<=2^42*2^(2*Z.of_nat k+5)*2^(10*d)*2^s).
 { eapply Z.le_trans;[exact M|]. rewrite !Z.mul_assoc.
   apply lin3xw6b_core.mle;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg;[unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_nonneg 4 (Z.of_nat k) ltac:(lia));lia|
     |apply Z.pow_nonneg;lia|exact B2].
   change (2^42) with 4398046511104. lia. }
 rewrite <-!Z.pow_add_r in B3 by lia.
 apply Z.pow_le_mono_r_iff in B3;[|lia|lia].
 pose proof (lin3e92_crossz.pK_big k ltac:(lia)). apply Z.div_le_upper_bound;lia.
Qed.
Lemma X_a ka : scale (PK ka)=16*(2^pK ka*2^pK ka*2^pK ka*2^pK ka).
Proof.
 unfold lin3e774_residue.scale. change 16 with (2^4). change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
 assert (0<=pK ka) by (unfold lin3e83_law.pK;lia). rewrite <-!Z.pow_add_r by lia. f_equal. unfold PK,lin3e83_law.pK. lia.
Qed.
Lemma p0_a ka : p4 (P0K ka)=2^pK ka*2^pK ka.
Proof. rewrite lin3e93_sweep.p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by (unfold lin3e83_law.pK;lia). f_equal. unfold lin3e83_law.pK. lia. Qed.
Lemma marg_poly ka : 16<=pK ka -> rungMarg ka<=2^31*pK ka^8.
Proof.
 intro H. unfold rungMarg,lin3e707_train.ceiling. assert (E:Z.of_nat ((4*P0K ka+16)^2)=(4*pK ka+16)^2) by (unfold lin3e83_law.pK;rewrite Nat2Z.inj_pow;f_equal;lia).
 rewrite E.
 assert (B4:((4*pK ka+16)^2+2)^4<=(32*pK ka^2)^4) by (apply Z.pow_le_mono_l;nia).
 replace ((32*pK ka^2)^4) with (1048576*pK ka^8) in B4 by ring. (clear - B4; lia).
Qed.
Theorem exact_core ka b c (w:nat) m s o : (6<=ka)%nat -> let a:=2^pK ka in let X:=scale (PK ka) in
 60*Z.of_nat w=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(lin3e83_law.uK ka*X)-2400*a-6400*lin3e83_law.uK ka-1164 ->
 15*c=Bp a*(N4*m)-480*a-1280*lin3e83_law.uK ka-292 ->
 352*X<15*c<=480*X -> 4096*(X*X)<=15*Z.of_nat w ->
 m=2^s*o -> Z.odd o=true -> 0<=s -> 2*pK ka/5<=s -> 0<=m -> 5*(N4*m)<a ->
 exactOK ka b c w.
Proof.
 intros K a X Hw Hc (Lo & Hi) Wl Hm Od S0 Sv M0 Hsz.
 assert (HX:X=16*(a*a*a*a)) by apply X_a. pose proof (p0_a ka) as P0. fold a in P0.
 assert (Pe:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,lin3e83_law.pK;lia).
 pose proof (lin3e92_crossz.uK_l ka ltac:(lia)) as U1. pose proof (lin3e92_crossz.pK_l ka) as Pl.
 assert (U7:4^6<=lin3e83_law.uK ka) by (unfold lin3e83_law.uK;apply Z.pow_le_mono_r;lia). change (4^6) with 4096 in U7.
 assert (PB:31399<=pK ka) by lia.
 assert (EP:2^38*pK ka^8<=2^s).
 { pose proof (exp_poly (pK ka) ltac:(lia)) as G. assert (2^(2*pK ka/5)<=2^s) by (apply Z.pow_le_mono_r;lia). lia. }
 assert (MP:rungMarg ka<=2^31*pK ka^8) by (apply marg_poly;clear - U1 Pl U7;lia).
 assert (Pp:0<=pK ka^8) by (apply Z.pow_nonneg;lia).
 assert (Pq:pK ka<=pK ka^8).
 { clear -PB. replace (pK ka^8) with (pK ka*pK ka^7) by ring. assert (0<pK ka^7) by (apply Z.pow_pos_nonneg;lia). nia. }
 assert (T0:0<2^s) by (apply Z.pow_pos_nonneg;(clear - S0;lia)).
 assert (O1:1<=o).
 { destruct (Z_lt_le_dec o 1) as [Q|Q];[|exact Q]. exfalso. assert (o<=0) by lia.
   assert (o=0 \/ o<0) as [->|Q2] by lia;[discriminate|]. assert (2^s*o<0) by (clear -T0 Q2;nia). lia. }
 assert (Sp:s+30<pK ka).
 { assert (A1:2^s*2^30<=5*(N4*m)) by (rewrite Hm;clear -T0 O1;nia). rewrite <-Z.pow_add_r in A1 by (clear - S0;lia).
   apply (Z.pow_lt_mono_r_iff 2);[(clear;lia)|unfold lin3e83_law.pK;(clear;lia)|]. fold a. lia. }
 set (al:=2^(pK ka-s-3)).
 assert (Ha:a=8*2^s*al).
 { unfold a,al. change 8 with (2^3). rewrite <-!Z.pow_add_r by (clear - S0 Sp;lia). f_equal. ring. }
 assert (Al:1<=al) by (unfold al;assert (2^0<=2^(pK ka-s-3)) by (apply Z.pow_le_mono_r;(clear - Sp;lia));(clear - H;lia)).
 assert (T8:8<=2^s) by (assert (2^3<=2^s) by (apply Z.pow_le_mono_r;(clear - PB Pl Sp Sv;lia));(clear - H;lia)).
 destruct (Z.odd_spec o) as [Ho _]. destruct (Ho Od) as (j & Hoj). clear Ho.
 assert (T10:1024<=2^s) by (assert (2^10<=2^s) by (apply Z.pow_le_mono_r;(clear - PB Pl Sp Sv;lia));(clear - H;lia)).
 assert (Ab:1024<=a) by (rewrite Ha;clear -T10 Al;nia).
 assert (SA:2^s<=a) by (rewrite Ha;clear -T8 Al;nia).
 unfold exactOK. cbv zeta. fold X. split;[lia|].
 destruct (Z_lt_le_dec (15*c) (lin3ya5_price.sideTop b*X)) as [Sd|Sd];[left;exact Sd|]. right.
 destruct (Z_lt_le_dec (472*X) (15*c)) as [Sd2|Sd2];[left;exact Sd2|]. right.
 set (P:=Z.of_nat (PK ka)) in *.
 set (E:=lin3e775_walk.shortE (PK ka) (PK ka) (24*X-c)).
 pose proof (lin3xv3_price.even_form (PK ka) (PK ka) (24*X-c) ltac:(unfold PK;(clear - PB Sp;lia))) as Ef. fold E in Ef. fold X in Ef.
 replace (X*(24*X-c)) with (24*(X*X)-X*c) in Ef by ring.
 set (r:=Z.of_nat w-16-6*P-E).
 assert (Hr:15*r=15*Z.of_nat w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76)) by (unfold r;(clear - E Ef P PB Sp X;lia)).
 destruct (need_form ka b ltac:(lia)) as (de & Nn & HL & Db). cbv zeta in Nn,HL. change (4^Z.of_nat (PK ka)) with X in HL. fold P in Db.
 set (Lt:=Z.of_N (LpN (lin3xw2_room.topB b (2*PK ka+2)))) in *.
 set (nd:=Z.of_N (lin3xw2_room.needB b (2*PK ka+2))) in *.
 set (U:=lin3xw2_room.unitB b) in *.
 assert (Hu:U=1 \/ U=4) by (unfold U,lin3xw2_room.unitB;destruct b;auto).
 assert (Hn:3*nd=128*U*(X*X)-8+3*de) by (clear -Nn HL;lia).
 set (S:=6400*lin3e83_law.uK ka+360*P+1660+60*de).
 assert (SB:Z.abs S<=2^15*pK ka) by (unfold S;clear -Db U1 Pl Pe PB;lia).
 assert (Big:180*(rungMarg ka+3)+3*Z.abs S+480<=4*2^s) by (clear -SB EP MP Pq Pp PB;lia).
 assert (Sa:Z.abs S<=a).
 { clear -SA SB EP Pq PB Pp. lia. }
 pose proof (far_zero a X P (lin3e83_law.uK ka) m (2^s) o j al U de (Z.of_nat w) c r HX Hw Hc Hr Hm Hoj Ha T8 Al Hsz M0 nd Ab Hn ltac:((clear - Hu PB Sp U; lia)) Sa) as FZ.
 pose proof (far_cut a X P (lin3e83_law.uK ka) m (2^s) o j al U de (Z.of_nat w) c r HX Hw Hc Hr Hm Hoj Ha (Z.lt_le_incl _ _ T0)) as FC.
 unfold dN in FZ,FC.
 assert (XX:1048576*(a*a)<=X*1).
 { rewrite HX. clear -Ab. assert (a*a*1048576<=a*a*(a*a)) by (apply Z.mul_le_mono_nonneg_l;nia). nia. }
 assert (M100:=marg_100 ka).
 assert (PA:P+100<=a) by (clear -Pe SA Pq Pp PB EP;lia).
 clear Hw Hc Ef Hm Hsz Sv EP MP Pq Pp U1 Pl.
 assert (AA:a<=a*a) by (clear -Ab;nia).
 destruct (Z_lt_le_dec (nd-r) 0) as [Dn|Dp].
 - left. unfold billN. cbv zeta. fold X P. fold U. rewrite P0. clear -Hr HL Nn FZ Dn Db XX PA AA. lia.
 - right. exists r. split;[unfold rungN15;cbv zeta;fold X P;exact Hr|].
   assert (XXc:X*(15*c)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - AA Ab Db Dp E FZ HL HX Ha Hr Hu Lo Lt Nn P PA PB Pe S Sd2 Sp U U7 Wl X XX a al nd r;lia)).
   assert (XXb:X*1<=X*X) by (apply Z.mul_le_mono_nonneg_l;(clear - AA Ab Db Dp E FZ HL HX Ha Hr Hu Lo Lt Nn P PA PB Pe S Sd2 Sp U U7 Wl X XX a al nd r; lia)).
   replace (X*(15*c)) with (15*(X*c)) in XXc by ring. replace (X*(472*X)) with (472*(X*X)) in XXc by ring.
   assert (R17:256*(X*X)-90*P-164<=15*r) by (clear -Hr XXc Wl;lia).
   split;[clear -R17 XXb XX PA AA;lia|].
   assert (Edge:forall w',(P0K ka+2<=w')%nat -> forall cc,cc=2 \/ cc=5 -> rungMarg ka+3<=Z.abs (nd-r-cc*Z.of_N (LpN w'))).
   { intros w' W' cc Hcc. destruct (cut_form w' s S0 ltac:(unfold lin3e83_law.pK in Sp;(clear - Db Dp HL HX Ha Hu Lt Nn P Pe S S0 SB Sp U U7 W' X a al nd r; lia))) as (be & Hbe).
     pose proof (FC nd (Z.of_N (LpN w')) be cc Hn Hbe) as F. fold S in F. destruct Hcc as [-> | ->];(clear - Big F Lt P S X nd r; lia). }
   assert (L0:3*Z.of_N (LpN (P0K ka+2))=64*(a*a)-1).
   { pose proof (lin3e17_law.LpN_Z (P0K ka+2)) as Lz. rewrite Lz. replace (Z.of_nat (Datatypes.S (P0K ka+2)%nat)) with (3+pK ka) by (unfold lin3e83_law.pK;(clear;lia)).
     assert (F:4^pK ka=a*a) by (rewrite <-P0,lin3e93_sweep.p4_eq;reflexivity).
     rewrite Z.pow_add_r by (unfold lin3e83_law.pK;(clear;lia)). change (4^3) with 64. rewrite F. reflexivity. }
   assert (Tw:(P0K ka+2<=lin3xw2_room.topB b (2*PK ka+2))%nat) by (unfold lin3xw2_room.topB,PK;destruct b;(clear - Dp Sp nd r; lia)).
   destruct (lin3xs8_ladder.pick (rungMarg ka) (nd-r) (P0K ka+2) ltac:(clear - M100;lia) ltac:(clear - AA Big Dp FZ HL HX Ha Hn Hu L0 Lt Nn P PA PB Pe S SA Sp U X XX a al nd r;lia) (fun w' H=>Edge w' H 2 (or_introl eq_refl)) (lin3xw2_room.topB b (2*PK ka+2)-(P0K ka+2)))
     as (w' & W1 & W2).
   { replace (P0K ka+2+(lin3xw2_room.topB b (2*PK ka+2)-(P0K ka+2)))%nat with (lin3xw2_room.topB b (2*PK ka+2)) by (clear - Dp Sp Tw nd r; lia). fold Lt. lia. }
   exists w'. split;[(clear - Dp Sp Tw W1 nd r; lia)|]. cbv zeta. fold nd. split;[exact W2|].
   pose proof (Edge w' (proj1 W1) 5 (or_intror eq_refl)). clear - H nd r;lia.
Qed.
End lin3xx5_core.

Module lin3ya5_site.
(* In both short merges one token is hidden. Only the fourth pair
   leaves an older frozen word and needs the price on a specific side. *)
Import lin3r_rules lin3b2_rle lin3h05_origin lin3e787_stop lin3e221_loop lin3e227_relay lin3h94_tail lin3e137_cnt lin3e35_kap lin3e83_law lin3e36_res
 lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3e221_blocks lin3xh4_ser lin3e108_l1s.
Local Open Scope nat_scope.
Definition shortRear k (four side:bool) :=
 if four then lin3ya5_route.rearAnym k side else lin3xu9_route.dropsRear k.
Theorem merge_tail o n Fb Q (four side:bool) w (R:list run) :
 let k:=level n in let m:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=mergeHead four m in let t:=mergeAge four d in let i:=mergeIndex four j in
 let a:=trailIndexO k o h in let u:=turnsLeftO o (S n) h in
 let left:=restAt k o (cntA (S n) o) h (Lres (S n) Fb) in
 first_dateO o k<=Q -> 2*m+12<=cntA (S n) o -> fitsK k (pairBase k o m+10) ->
 stopSpec k j d (if four then MergeFour else MergeTwo) ->
 (if four then w=produced k j d /\ lin3xx5_lift.exactOK k side (lin3e701_range.deficit k i (2+t)) w
  else lin3xu9_lift.gapSize k w /\ (11*2^pK k<=75*Yq k i (2+t))%Z) ->
 lin3e448_cross.arrival_data k i t ->
 exists v vs g p rest Rt dst,lin3e448_cross.before_merge k i t w left (den R 0inf) -[tm]->+ dst /\
  (L6K k<=v)%N /\ lin3e707_token.broad k v /\ shortRear k four side vs g p rest Rt R /\
  lin3f11_walk.seriesW k v t (tailSeedO o (S n)+1) u
    (trlO k (i0K k+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) /\
  tailAtO o n (Lres (S n) Fb) h a t v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros k m j d h t i a u left L Room Fit Test Band Data.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (Stop:enables k i t /\ ~lin3e221_full.mergeOK k i t).
 { destruct four;[exact (proj2 (proj2 (proj2 Test)))|exact (proj2 Test)]. }
 destruct (merge_series o n Q four L Room (proj1 Stop) (proj2 Stop))
   as ((A4 & X & Ex & P2 & Ei) & (V2 & V1 & Cap) & Trail).
 fold k m j d h t i a in A4,X,Ex,P2,Ei,V2,V1,Cap,Trail.
 assert (Go:exists jj,jj<=1 /\ lin3xu9_lift.dropEndG (shortRear k four side) k jj left
   (lin3e9_inv.btoks (blocks k i t)) (lin3e448_cross.before_merge k i t w left (den R 0inf)) R).
 { destruct four.
   - destruct Band as (-> & B).
     pose proof Test as (_ & M2 & E4 & _).
     exact (lin3xx5_lift.base_exact k side i t K V2 Data left _ R
       (lin3ya5_lift.produced_gap k j d K M2 E4) B).
   - destruct Band as (Gs & Lo).
     pose proof (lin3xu9_site.merge_window k i t K ltac:(rewrite <-Ei;exact Ex) (proj1 Stop) Lo) as Win.
     exact (lin3xu9_lift.base_drops k i t K V2 Data Win left w R Gs). }
 destruct Go as (jj & _ & v & vs & g & p & rest & Rt & Bs & _ & Pay & Bv & Rear & HB & Gap & Path).
 assert (Ea:a<=pairBase k o m+10 /\ 2*h+4<=cntA (S n) o /\ 1<=t).
 { clear -X Room. unfold h,t,mergeAge,mergeHead,pairBase,firstIndex in *. destruct four;repeat split;lia. }
 destruct Ea as (Ea & N & T).
 pose proof (lin3e704_hidden.hidden_trail k (pairBase k o m+10) a t v (lin3e20_zone.trailRuns (vs++[g]) Rt)
    left Bs (g+2)%N Rt K Fit (conj A4 Ea) T) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 specialize (Start V1 Cap HB ltac:(lia) ltac:(replace (g+2-2)%N with g by lia;exact Gap)).
 pose proof (lin3h96_stop.stop_fits o n h t A4 X N T Ex P2) as Fits.
 destruct (lin3v09_head.cross_core o n (Lres (S n) Fb) h a t v _ _ A4 T X N Ex
   ltac:(fold k a;clear -P2;lia) (or_introl Fits) Pay Start) as (dst & Run & End).
 exists v, vs, g, p. exists rest, Rt, dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 exact (conj Pay (conj Bv (conj Rear (conj (proj1 (Trail v Pay)) End)))).
Qed.
End lin3ya5_site.
