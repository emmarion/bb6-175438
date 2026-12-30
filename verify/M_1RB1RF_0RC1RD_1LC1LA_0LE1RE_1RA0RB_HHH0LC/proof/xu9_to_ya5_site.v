(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e108_to_xv8_fall
 e112_to_e216_room e121_to_e202_path e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e26_to_e34_link e270_to_e615_leaf
 e326_to_e326_convert e331_to_e709_stage e33_to_e108_tow e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e450_to_xw2_fold e494_to_h10_route e556_to_i44_tape e702_to_xd9_head e708_to_v21_tight e74_to_e96_ind e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi ex4_to_xp0_read f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep r2_to_r6_sym
 r_to_t_count v07_to_xw2_touch w58_to_xw2_room xv3_to_ya5_walk xw8_to_xx5_room.
From L3 Require lin3xw6b_core lin3xx5_rest.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation produced := lin3e222_pair.produced.

Module lin3xu9_route.
(* A direct landing ends on K1. Its size is independent of the number of dropped markers. *)
Import lin3e221_loop lin3r_rules lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e93_sweep lin3e709_walk lin3e707_token
 lin3e223_place lin3e20_zone lin3e714_reserve lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Definition dropsW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(2*PK (level n)+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1).
Definition dropsP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (dropsW RT u t) 3 e.
(* what stands behind the head *)
Definition dropsRearB ka (b:bool) := lin3xv3_num.dropsRearG (lin3ya5_price.wordPriceB ka b) ka.
End lin3xu9_route.

Module lin3xu9_lift.
(* The cascade at a stop's merge (pair two).  X = 4^PK, A = the merge's deficit.
   fam_base  : the stop's residue (goodE) holds for every seed of the cascade.
   strip_two identifies the two possible strips at a merge. *)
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
Theorem fam_base ka x : (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> fam (PK ka) (hK ka) x.
Proof.
 intros K R s [z E]. pose proof (mZ_pos (hK ka)) as M0.
 pose proof (base_seed ka (x-z*mZ (hK ka)) 24 K) as B. cbv zeta in B.
 assert (R1:(x-z*mZ (hK ka)) mod mZ (hK ka)=clK ka) by (replace (x-z*mZ (hK ka)) with (x+(-z)*mZ (hK ka)) by ring;rewrite Z.mod_add by lia;exact R).
 assert (Es:24*scale (PK ka)-chargeAt (PK ka) (x-z*mZ (hK ka))=s).
 { rewrite E. unfold lowStart,chargeAt. rewrite (scaleS (S (hK ka))). change (mZ (hK ka)) with (scale (S (hK ka))). ring. }
 rewrite Es in B. exact (lin3e774_land.seed_of goodE goodE_L _ _ _ (B R1)).
Qed.
(* a Walk whose markers read as the head hd and the trail vs, g in front of what stands behind the drops *)
Definition dropEndG (Rear:list N->N->nat->nat->list run->list run->Prop) ka j l (Bs0:list nat) src (R:list run) := exists hd vs g p rest Rt Bs,
 length vs=j /\ (L6K ka<=hd)%N /\ lin3e707_token.broad ka hd /\ Rear vs g p rest Rt R /\ ge2 Bs /\
 lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf /\
 src -[tm]->+ Walk (ls l Bs0) Bs (g+2)%N Rt.
Definition gapSize ka w := 2*p4 (upperP ka)<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Lemma upper_square ka : (3<=ka)%nat -> 4096*(scale (PK ka)*scale (PK ka))<=p4 (upperP ka).
Proof.
 intro K. unfold upperP. rewrite lin3e724_tok.next_square.
 pose proof (scale_pos (PK ka)). unfold scale in *. nia.
Qed.
(* from a slot visit to the walk, any strip *)
Theorem slot_drops (Price:nat->nat->Prop) ka x a b e j (Bs0:list nat) l w R src : let P:=PK ka in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> lin3xt9_core.ddSlot P x e a b -> (j<=1)%nat -> onStrip P j x -> 15*chargeAt P x<=480*scale P -> (4100<=w)%nat ->
 (forall ws q n T v,fallsTo P j x ws q n T v -> -T<=8*scale P -> shortCost q n T<=Z.of_nat w-4 /\ Price (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))) ->
 src=pos P a b (sixGap P-e) P (ls l Bs0) (Dd *> [S0]^^w *> den R 0inf) ->
 dropEndG (dropsRearG Price ka) ka j l Bs0 src R.
Proof.
 intros P K Mod Slot J Str Hi W41 Pay ->.
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 destruct (drops_h ka K) as [H2 H4]. fold P in H4.
 set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Ep:p4 P=scale P) by apply p4_eq.
 assert (Hv:6*Z.of_N (LpN P)+2<=KR P-3*x+6) by (unfold chargeAt in Hi;(clear - EK Ep Hi LA Mod P Pe h; lia)).
 assert (Jp:(P0K ka+1<=P-j)%nat) by (clear - Big J Pe;lia).
 pose proof (slot_visit P h x a b e j (P0K ka) P Rg H2 ltac:(lia)
   (fam_base ka x K Mod) Slot Str ltac:(lia)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & Ch & ((_ & Nl & Tneg & _ & Tm) & T8 & Mk) & Hd).
 pose proof (Pay ws q n T v Fl T8) as Pay1. destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). pose proof (upper_square ka K) as Up. fold P in Up.
 destruct (drop_walk Price ka _ j ws q n T v w R ltac:(fold P;(clear - Big J Jp P Pe h; lia)) ltac:(fold P;(clear - Big Hn J Jp P Pe Sum h; lia)) Hn Nl ltac:(lia) T8 Tm V6 Up ltac:(fold P;(clear - AB Ep J Jp LA NA P Pe h; lia)) ltac:(fold P;(clear - AB P;lia)) W41 Pay1 Ch)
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
 (forall ws q n T v,fallsTo (PK ka) j (remT ka i (2+t)) ws q n T v -> -T<=8*scale (PK ka) -> shortCost q n T<=Z.of_nat w-4 /\ Price (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))) ->
 forall l R,dropEndG (dropsRearG Price ka) ka j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data J St Hi W Pay l R. pose proof (base_contact ka i t K Data) as C. cbv zeta in C. pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 refine (slot_drops Price ka x (exS P (Z.to_N x)) (exN P (Z.to_N x)) 4 j (btoks (blocks ka i t)) l w R _ K Mod (conj _ C) J St Hi W Pay _);[(clear;lia)|].
 unfold before_merge,pos,Arr,trainS,sixGap. fold P x. rewrite lin3e0_fastphi.LpF_eq,?Nat2N.id. reflexivity.
Qed.
Lemma strip_two P x : (1<=P)%nat -> 352*scale P<15*chargeAt P x<=480*scale P -> exists j,(j<=1)%nat /\ onStrip P j x /\ (j=0%nat -> 15*chargeAt P x<=472*scale P).
Proof.
 intros B H. destruct (Z_le_gt_dec (15*chargeAt P x) (472*scale P)) as [A|A];[exists 0%nat|exists 1%nat];(split;[lia|]);(split;[|lia]);unfold onStrip,lowStart;cbn [raise];
  replace (S (P-1)) with P by lia;rewrite ?scaleS;split;lia.
Qed.
(* Bounds common to all three payments. *)
Lemma size_nums ka : (3<=ka)%nat -> let P:=PK ka in (4<=P)%nat /\ 1000000<=scale P /\ p4 (P0K ka)<=scale P /\ 1000000*scale P<=scale P*scale P /\ Z.of_nat P<=scale P.
Proof.
 intro K. pose proof (regP ka K) as Rg. pose proof (n_A (PK ka) Rg) as NA. fold (scale (PK ka)) in NA. pose proof (A_big (PK ka) Rg) as AB. fold (scale (PK ka)) in AB. pose proof (proj1 Rg) as Big. cbv zeta.
 pose proof (scale_mono (P0K ka) (PK ka) ltac:(unfold PK;lia)) as M. rewrite (p4_eq (P0K ka)). fold (scale (P0K ka)).
 assert (XX:1000000*scale (PK ka)<=scale (PK ka)*scale (PK ka)) by (apply Z.mul_le_mono_nonneg_r;lia). repeat split;lia.
Qed.
End lin3xu9_lift.

Module lin3xu9_high.
(* The cascade in front of a lean closing gap (a CrossTwo stop in the six-gap; X = 4^PK, A = the merge's deficit two indices on, 32 X < A).
   first_high : the climber drops the marker of the closing gap and stands behind the surviving marker 6 LpN P + 2: `highSlot`.
   high_drops : on strip j = S i the walk leaves the lean head 6 LpN P, then i+1 dropped markers, a gap and the word WOv(p+1), p + i + 1 = 2 PK + 2
   (dropsRearB). *)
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
Theorem high_drops ka (side:bool) d s n G i (w:nat) R :
 let P:=PK ka in let q:=(P-1)%nat in let x:=UKg P-d in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P -> (S i<=P0K ka)%nat -> onStrip P (S i) x ->
 (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N -> UKg P-Z.of_N (G-bOf (S P) s)=d ->
 LandP q (Z.to_N (UKg q-d)) -> 0<=UKg q-d -> gapSizeR ka w ->
 exists vs g p rest Rt blk,
 length vs=S i /\ lin3xu9_route.dropsRearB ka side vs g p rest Rt R /\ ge2 blk /\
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
 assert (Ep:p4 P=scale P) by apply p4_eq. fold P in W. rewrite Ep in W.
 pose proof (high_visit P h x a b (6*LpN P-4)%N i (P0K ka) P Rg H2 ltac:(lia)
   (lin3xu9_lift.fam_base ka x K Mod) Slot Str ltac:(lia)) as Vis.
 assert (C:4*x=chargeAt P x-12*Z.of_nat P-16) by (unfold chargeAt;lia).
 destruct (cascadeH P i x) as [ws [[[q1 n1] T] v]]. destruct Vis as (Fl & Ch & ((_ & Nl & Tneg & _ & Tm) & T8 & Mk)).
 destruct (small_or_top P x (S i) _ _ _ _ _ ltac:(clear - AB Big C Ep Hd I2 LA Lo P Pe h x;lia) Str Fl T8) as [Tn2 | [Bad _]];[|discriminate].
 destruct (lin3xu9_lift.size_nums ka K) as (_ & XB & PX & XX & _). fold P in XB,PX,XX. assert (W41:(4100<=w)%nat) by (clear - W XB XX;lia).
 destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). cbn [length] in Lw.
 pose proof (lin3xu9_lift.upper_square ka K) as Upq. fold P in Upq.
 assert (Bill:billB ka side q1 n1 T w).
 { apply bill_budget;fold P;clear -Big Pe Hn Sum I2 Tn2 PX XB W;lia. }
 pose proof (payB_of_bill ka side q1 n1 T w
   ltac:(unfold lin3e774_residue.marginSize in Tn;clear -Tn;lia) Bill (proj2 W) W4) as Pay1.
 destruct (drop_walk (wordPriceB ka side) ka _ (S i) ws q1 n1 T v w R ltac:(fold P;(clear - I2 Pe;lia)) ltac:(fold P;(clear - I2 Pe Hn Sum;lia)) Hn Nl ltac:(unfold lin3e774_residue.marginSize in Tn;(clear - Tn;lia)) T8 Tm V6 Upq ltac:(fold P;(clear - Lo Up;lia)) ltac:(fold P;(clear - AB;lia)) W41 Pay1 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
 destruct (marker_trail ka (p4 (P0K ka)) (sixLabel P::ws) v g Rt V6 W6 Mk ltac:(clear;lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 cbn [List.hd] in Eh.
 assert (E6:hd=(6*LpN P)%N) by (rewrite Eh;unfold sixLabel;(clear - C P; lia)). clear Eh. rewrite E6 in Gap,Bv. clear E6 hd.
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 exists vs. exists g. exists p. exists rest. exists Rt. exists (Z.to_N v::leftOf (sixLabel P::ws)).
 split;[rewrite Lv;cbn [length];(clear - Big Hd Lw P h x; lia)|]. split.
 { unfold lin3xu9_route.dropsRearB,dropsRearG. fold P. split;[rewrite Lv;cbn [length];(clear - Big Hd Lw P Pj h x; lia)|]. split;[(clear - AB Big C Ep Hd Hn I2 LA Lo P Pe Pj Sum h x; lia)|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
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
Import lin3r_rules lin3k_phi lin3b1_jump lin3e9_unit lin3e9_inv lin3e16_turn lin3e18_geo lin3e18_inv lin3e20_zone lin3e26_step lin3e33_trunc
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
Theorem high_step (side:bool) i0 a m (w:nat) Rr lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (S m + 1) -> capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in let x := remT ka (i + 2) (m + 3) in
  valOKh ka (i + 2) (m + 3) ->
  32*scale Pv+64*Z.of_nat Pv+1000<=chargeAt Pv x -> 2*chargeAt Pv x<=69*scale Pv -> (S i0<=P0K ka)%nat -> onStrip Pv (S i0) x ->
  gapSizeR ka w ->
  TrL ka a (S m) (6 * LpN Pv)%N [] (trainRuns Pv w Rr) (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists vs g p rest Rt cf', cf -[tm]->+ cf' /\ length vs=S i0 /\ lin3xu9_route.dropsRearB ka side vs g p rest Rt Rr /\
   TrL ka (a + 2) (m + 1) (L6K ka) [] (trailRuns (vs++[g]) Rt) lb cf'.
Proof.
  intros Ha Hm2 Hm1 i He Hcap t x Val Lo Up I2 Str W HI. unfold TrL, TrS in HI. cbn [runsL] in HI. fold i in HI.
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
  assert (Hm : (1 <= m < length (rzT ka i (S m)))%nat) by (rewrite rzT_len; lia).
  assert (Erm : nth m (rzT ka i (S m)) 0 = remT ka i (m + 2)) by (apply (nth_rzT ka i (S m) m); (clear; lia)).
  assert (Elast : last (firstn m (rzT ka i (S m))) 0 = remT ka i (m + 1)).
  { rewrite (firstn_rzT ka i (S m) m ltac:(clear;lia)). apply rzT_last. lia. }
  assert (Hcap' : 1021 * vv cr (last (firstn m (rzT ka i (S m))) 0) <= 255 * (AP Pv + 1) + cr).
  { rewrite Elast. apply (cap26_closed ka Hk i (m + 1) ltac:(clear - Hm i;lia) He1). replace (S (m + 1)) with (m + 2)%nat by lia. exact Hcap. }
  assert (Esk : skipn (S m) (rzT ka i (S m)) = []) by (apply skipn_all2; rewrite rzT_len; lia).
  set (rzp := firstn m (rzT ka i (S m))) in *.
  pose proof (last_gap P0v (hK ka) (clK ka) (hl_K ka Hk) (wok_K ka Hk) cr (res_K ka Hk) HP0 (hcr0_K ka Hk) _ m HT Hm Hcap') as Xg. cbv zeta in Xg.
  change (2 * P0v + 2)%nat with Pv in Xg. fold rzp in Xg. rewrite Erm, ERe in Xg. pose proof (hcr0_K ka Hk) as Hcr0.
  set (re := reOf cr (last rzp 0)) in *. set (s1 := exS Pv (Z.to_N re)) in *. set (n1 := exN Pv (Z.to_N re)).
  set (G := Z.to_N (KR Pv - 3 * remT ka i (m + 2))) in *. destruct Xg as (Hs1 & Hb & EG & _).
  assert (Ed : UKg Pv - Z.of_N (G - bOf (S Pv) s1) = d) by (rewrite EG; reflexivity).
  assert (ExU : UKg Pv - d = x) by (unfold d; ring).
  destruct (high_drops ka side d s1 n1 G i0 w Rr Hk ltac:(rewrite ExU;exact Mod) ltac:(rewrite ExU;exact Lo) ltac:(rewrite ExU;exact Up) I2 ltac:(rewrite ExU;exact Str) Hs1 Hb Ed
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
    unfold TrL, TrS. cbn [runsL].
    replace (a + 2 - 4)%nat with (a - 2)%nat by (clear - i re rzp s1; lia). replace (a + 2 - 2)%nat with a by (clear - i re rzp s1; lia).
    replace (i0K ka + a)%nat with (i + 2)%nat by (unfold i; (clear - Ha i re s1; lia)).
    fold rzp re in HI'.
    unfold re, rzp in HI'. rewrite (firstn_rzT ka i (S m) m ltac:(clear;lia)) in HI'.
    rewrite (nx_grow ka Hk i m ltac:(clear - Hm; lia) He1) in HI'.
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
Lemma gap_two ka i t j d s x : 3<=ka -> lin3e221_blocks.enables ka j d ->
 lin3e224_rear.carryData ka i t s x -> lin3e223_cycle.gates ka i t ->
 lin3xu9_lift.gapSize ka (lowerGap ka j d (bigToken s x)).
Proof.
 intros K One C A.
 destruct (lin3f16_price.carried_token _ _ _ _ _ K A C) as ((T1 & T2) & T3).
 pose proof (lin3f14_gap.enabled_rem _ _ _ K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA.
 pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq.
 pose proof (lin3e38_sz.A_big _ R) as Big.
 set (a:=(4^Z.of_nat (PK ka))%Z) in *.
 assert (Sq:(a<=a*a)%Z) by (clear - Big;nia).
 unfold lin3xu9_lift.gapSize,lowerGap. split;[lia|lia].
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
   a = 2^pK, X = 16 a^4, m = the pair's amount = t0 o (t0 = 2^s, o odd), a = t0 al, Y6 = N4 m, 5 Y6 < a.
   far_cut    : for need = (128 U X^2 - 8)/3 + delta, d = need - r and any cut c L with 3 L = 8 t0 be - 1:
                |180 (d - c L) - 3 S - 60 c| >= 4 t0,  S = 6400 u + 360 P + 1660 + 60 delta  (2-adic: the odd part 3*1021*1025*o survives).
   far_zero   : |d| >= X because the coefficient of X in 60 d is 128 modulo 256. *)
Import lin3xx5_rest.
Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Lemma scaled_abs t q : 0<=t -> 1<=Z.abs q -> t<=Z.abs (q*t).
Proof. intros T Q. rewrite Z.abs_mul,(Z.abs_eq t) by lia. nia. Qed.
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
Definition dN (need:Z) := need-r.
(* Bp a = 4*(2*B-1). This makes the coefficient of X in 60 d an odd
   multiple of 128 and leaves an odd multiple of 4 m at the next scale. *)
Let B := 4800*(a*a*a)+240*(a*a)-10*a.
Let W := (10*U-240)*X+1021*522750*(2*B-1)*m+7.
Lemma shortfall need : 3*need=128*U*(X*X)-8+3*de ->
 60*dN need=128*(2*W+1)*X-1021*1025*(Bp a*m)+2400*a+(6400*u+360*P+1660+60*de).
Proof.
 intro Hn. unfold dN. replace (60*(need-r)) with (20*(3*need)-4*(15*r)) by ring.
 rewrite Hn,Hr. replace (4*(15*w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76)))
   with (60*w-360*P-960-128*X*(15*c)+45056*(X*X)+304) by ring.
 rewrite Hw,Hc. unfold W,B,Bp. ring.
Qed.
Hypothesis Hm : m=t0*o.
Hypothesis Ho : o=2*j+1.
Hypothesis Ha : a=t0*al.
Hypothesis T0 : 0<=t0.
Theorem far_cut need L be cc : 3*need=128*U*(X*X)-8+3*de -> 3*L=8*t0*be-1 ->
 4*t0<=Z.abs (180*(dN need-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc).
Proof.
 intros Hn HL. set (X' := 2*al*(a*a*a)).
 set (R:=3*128*(2*W+1)*X'-3*1021*1025*B*o+900*al-60*cc*be).
 assert (E:180*(dN need-cc*L)-3*(6400*u+360*P+1660+60*de)-60*cc=(3*1021*1025*o+2*R)*(4*t0)).
 { replace (180*(dN need-cc*L)) with (3*(60*dN need)-60*cc*(3*L)) by ring.
   rewrite (shortfall need Hn),HL. unfold R,X',B,Bp. rewrite HX,Hm,Ha. ring. }
 rewrite E. apply scaled_abs;[lia|clearbody R;clear -Ho;lia].
Qed.
Hypothesis Hsz : 5*(N4*m)<a.
Hypothesis M0 : 0<=m.
Theorem far_zero need : 1024<=a -> 3*need=128*U*(X*X)-8+3*de ->
 Z.abs (6400*u+360*P+1660+60*de)<=a -> X<=Z.abs (dN need).
Proof.
 intros AB Hn Hs. pose proof (shortfall need Hn) as E.
 pose proof (bp_bound a ltac:(lia)) as Bnd.
 assert (B0:0<=Bp a*m<=40320*(a*a*a)*m) by (clear -Bnd M0;nia).
 assert (B1:0<=(a*a*a)*(5*(N4*m))<=(a*a*a)*a) by (clear -AB M0 Hsz;nia).
 assert (B2:0<=1021*1025*(Bp a*m)<=2*X) by (clear -B0 B1 HX;nia).
 assert (Xa:2401*a<=X) by (clear -AB HX;assert (150<=a*a*a) by nia;nia).
 clearbody W. clear -E B2 Xa Hs.
 assert (G:X<=Z.abs ((2*W+1)*X)) by (apply scaled_abs;lia).
 rewrite <-Z.mul_assoc in E. lia.
Qed.
End Far.
End lin3xx5_far.

Module lin3ya5_lift.
(* The gap produced by the fourth merge has at least 4096/15 X²
   cells. This covers the uniform budget on every shorter descent. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e9_inv lin3e774_residue lin3e772_index lin3e35_kap lin3e448_cross lin3e701_range lin3e775_bill lin3e775_walk
 lin3e37_lean lin3e223_place lin3e35_cst lin3e93_sweep lin3xu2_core lin3ya5_price lin3e92_crossz lin3e221_blocks lin3e92_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition quadGap ka w : Prop := 4096*(scale (PK ka)*scale (PK ka))<=15*Z.of_nat w /\ Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Theorem produced_gap ka i t : (3<=ka)%nat -> lin3e221_full.mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) -> quadGap ka (produced ka i t).
Proof.
 intros K M E. destruct (lin3f14_gap.cycle_band ka i t K M E) as (L & U & R).
 split;[exact L|]. split;[|exact R].
 pose proof (lin3xu9_lift.upper_square ka K). unfold scale in *. lia.
Qed.
Lemma quad_size ka w : (3<=ka)%nat -> quadGap ka w -> (4100<=w)%nat.
Proof. intros K (W & _). destruct (lin3xu9_lift.size_nums ka K) as (_ & XB & _ & XX & _). lia. Qed.
End lin3ya5_lift.

Module lin3xx5_walk.
(* The number of dropped markers and the width of the frozen word add
   to 2*PK+2. Each marker delays entry by one and saves one in the read.
   A second word costs 2*PK+7-x, even when the first uses a rung. *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e709_walk lin3e707_token lin3e20_zone lin3e714_reserve lin3f10_guard lin3i03_meter lin3e105_skel lin3f11_walk
 lin3e51_wakef lin3e223_place lin3e93_sweep lin3xt6_core lin3xx5_room.
Local Open Scope nat_scope.
Definition due k b (four:bool) p rest := lin3ya5_price.wordPriceB k b p rest \/
 (four=true /\ p=2*PK k+2 /\ rungOKm k b rest).
Theorem short_walk r k x f w0 t u n v vs p os g rest (four:bool) G0 d0 :
 p+length vs=2*PK k+2 -> P0K k+1<=p ->
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> Forall (broad k) vs -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 ->
 due k (lastSide f u) four p rest -> (four=true -> lin3f15_child.rearPrice k G0) ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\
  q+t+(if four then x else 0)=w0+u*(PK k+3)+n+(if four then 4*PK k+12 else 2*PK k+5)+(if lastSide f u then 0 else 1) /\
  margin (r+1) (p4 (upperP k)) (if four then KV else K1) (if four then x else 1-x) q
   (if four then rN (N.of_nat G0-bneed (2*PK k+3)) else 3) e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den (if four then lin3f01_enter.olderRuns k G0 Rr else Rr) 0inf ->
    den (runsL k os (trailRuns (vs++[g]) R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros Pj Pl X Xf R R1 K Ser U N T W Bv Bvs Bg Res Price Rear F.
 destruct (lin3xs8_wcore.wide_finish r k x f w0 t u n v os d0 (vs++[g]) (v::vs) g
   X Xf R R1 K Ser U (proj2 N) T W eq_refl ltac:(cbn [length];lia) (Forall_cons _ Bv Bvs) Bg F)
   as (c & obj & len & s & Run & C & Ph & Eq).
 assert (c=0) by (destruct C as [->|[E _]];[exact Res|discriminate]). subst c.
 destruct (lin3h96_series.scales k u K U) as ((Big & _) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 set (b:=lastSide f u) in *.
 set (q:=startQ x (negb b) (w0+u*(PK k+3)+n-t+S (length vs))).
 assert (Q:q+t=w0+u*(PK k+3)+n+1+length vs+(if b then 0 else 1-x)).
 { unfold q,startQ. destruct b;cbn [negb];lia. }
 assert (M:if b then margin (r+1) (p4 (upperP k)) K1 (1-x) q 0 s else margin (r+1) (p4 (upperP k)) KE x q 0 s)
   by (unfold q;destruct b;exact Ph).
 clearbody q.
 assert (Room:66<=q /\ q+2*(2*PK k+2)+8<=lin3e707_train.ceiling k).
 { clear -Q W T X N Pj Big PKe Mu Mu4 Sq Mv Cl. destruct b;lia. }
 destruct Price as [Paid | (-> & -> & Ro)].
 - destruct (lin3ya5_walk.read_word (r+1) k x b q s p rest X (proj1 R1) K ltac:(lia) (proj1 Room) ltac:(lia) Paid M)
     as (word & cost & e & Read & Out & Word).
   pose proof (StepM_trans _ _ _ _ _ _ _ Run Read) as Step.
   destruct four.
   + destruct (Rear eq_refl) as (Bc & Bound).
     destruct (lin3xs8_wcore.older_K (r+1) k x (q+p+2+(if b then 0 else x)) 3 e (N.of_nat G0) X (proj1 R1) K
       ltac:(lia) ltac:(destruct b;lia) Bc Bound (or_introl eq_refl) Out) as (d & E & D).
     eexists. do 2 eexists. exists d. split;[exact (StepM_trans _ _ _ _ _ _ _ Step E)|].
     split;[|split;[exact D|]];[clear -Q X Pj;destruct b;lia|].
     intros R0 Rr H. cbv beta. rewrite Eq,H,Word,lin3f15_child.older_item. reflexivity.
   + eexists. do 2 eexists. exists e. split;[exact Step|]. split;[|split;[exact Out|]];[clear -Q X Pj;destruct b;lia|].
     intros R0 Rr H. cbv beta. rewrite Eq,H,Word. reflexivity.
 - destruct (rung_readm (r+1) k b x q s rest G0 X (proj1 R1) K Ro (Rear eq_refl) ltac:(lia) (proj2 Room) M)
     as (word & cost & e & Read & Out & Word).
   eexists. do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Run Read)|].
   split;[|split;[exact Out|]];[clear -Q X Pj;destruct b;lia|].
   intros R0 Rr H. cbv beta. replace (S (2*PK k+2)) with (2*PK k+3) in H by lia.
   rewrite Eq,H,Word,lin3f01_enter.older_runs. reflexivity.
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
End lin3ya5_route.

Module lin3xx5_lift.
(* Only a full-height word with no dropped marker needs a precise price. *)
Import lin3r_rules lin3b1_jump lin3b2_rle lin3e9_inv lin3e774_residue lin3e775_seed lin3e772_index lin3e38_sz lin3e35_kap lin3e35_wok lin3e212_merge
 lin3e448_cross lin3e701_range lin3e775_bill lin3e775_walk lin3e17_law lin3e35_cst lin3e93_sweep lin3xu2_seed lin3xu2_core lin3ya5_price lin3e221_blocks
 lin3e92_inv lin3xv3_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation quadGap := lin3ya5_lift.quadGap.
Import lin3ya5_route lin3xw2_room.
Definition exactOK ka b c w : Prop := let P:=PK ka in let X:=scale P in
 352*X<15*c<=480*X /\
 (15*c<=472*X ->
   let r:=Z.of_nat w-4-shortCost P P (24*X-c) in
   Z.of_N (needB b (2*P+2))+p4 (P0K ka)<=r \/ (0<=r /\ lin3xx5_room.rungNm ka b r)).
(* Both mergers contact the same two strips. A full-height word can
   require a rung only when an older word must also be read. *)
Definition basePay ka b (four:bool) c w :=
 if four then quadGap ka w /\ exactOK ka b c w
 else lin3xu9_lift.gapSize ka w /\ 352*scale (PK ka)<15*c<=480*scale (PK ka).
Theorem base_read ka b four i t : (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 forall l w R,basePay ka b four (deficit ka i (2+t)) w ->
 exists j,(j<=1)%nat /\ lin3xu9_lift.dropEndG (lin3xv3_num.dropsRearG (lin3xx5_walk.due ka b four) ka)
    ka j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data l w R Pay.
 set (P:=PK ka). set (x:=remT ka i (2+t)).
 assert (Bounds:quadGap ka w /\ 352*scale P<15*chargeAt P x<=480*scale P).
 { destruct four;[exact (conj (proj1 Pay) (proj1 (proj2 Pay)))|].
   destruct Pay as (((L & H) & Mod) & Bd). split;[|exact Bd].
   pose proof (lin3xu9_lift.upper_square ka K). unfold quadGap;lia. }
 destruct Bounds as (Gap & Bd). destruct (lin3xu9_lift.size_nums ka K) as (Big & XB & PX & _).
 destruct (lin3xu9_lift.strip_two P x ltac:(unfold P;lia) Bd) as (j & J & St & J0).
 exists j. split;[exact J|]. refine (lin3xu9_lift.base_ends _ ka i t j w K V Data J St (proj2 Bd)
   (lin3ya5_lift.quad_size ka w K Gap) _ l R).
 intros ws q n T v Fl T8. fold P x in Fl. destruct Gap as (W & Wh & W4).
 fold P in Big,XB,PX,W,T8. pose proof Fl as (_ & _ & _ & N & Sum & Tn & _).
 assert (Direct:billB ka b q n T w \/ (four=true /\ (q+n=2*P)%nat /\ 0<=Z.of_nat w-4-shortCost q n T /\
         lin3xx5_room.rungNm ka b (Z.of_nat w-4-shortCost q n T))).
 { destruct (small_or_top P x j ws q n T v ltac:(lia) St Fl T8) as [Small|(-> & -> & -> & ->)].
   - left. apply bill_budget;fold P;lia.
   - destruct four.
     + destruct Pay as (_ & Exact). change (exactOK ka b (chargeAt P x) w) in Exact.
       destruct (proj2 Exact (J0 eq_refl)) as [Fits|Rung].
       * left. unfold billB. cbv zeta. pose proof (lin3xu9_price.cost_sum b P P (lowStart P x)) as C.
         cbv zeta in C. fold P in Fits. replace (2*P+2)%nat with (P+P+2)%nat in Fits by lia.
         unfold topB in C. unfold lowStart in *. clear -C Fits. lia.
       * right. split;[reflexivity|]. split;[lia|exact Rung].
     + destruct Pay as (((Lo & _) & _) & _). pose proof (lin3xu9_lift.upper_square ka K) as U. fold P in U.
       assert (B:scale P*(-lowStart P x)<=scale P*(8*scale P)) by (apply Z.mul_le_mono_nonneg_l;lia).
       rewrite Z.mul_opp_r in B. left. apply bill_budget;fold P;lia. }
 destruct Direct as [B|(Four & Q & Pos & Room)].
 - destruct (payB_of_bill ka b q n T w ltac:(unfold marginSize in Tn;lia) B Wh W4)
     as [Cost Price]. exact (conj Cost (or_introl Price)).
 - split;[lia|]. right. split;[exact Four|]. split;[unfold P in Q;lia|].
   unfold lin3xx5_room.rungOKm. rewrite Z2Nat.id by lia. exact Room.
Qed.
End lin3xx5_lift.

Module lin3xx5_core.
(* Write the pair amount as m = 2^s o with o odd. If no marker falls,
   the distance d from the required gap is at least X in absolute value.
   If the word is short of room, far_cut keeps d away from every rung
   boundary. This gives the required margin at a lower rung.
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
Lemma v_band k d s : (6<=k)%nat -> 0<=d -> 8*d+26<=s ->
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
 assert (Pq:pK ka<=pK ka^8).
 { replace (pK ka) with (pK ka^1) at 1 by ring. apply Z.pow_le_mono_r;lia. }
 assert (T0:0<2^s) by (apply Z.pow_pos_nonneg;lia).
 assert (O1:1<=o).
 { destruct (Z.eq_dec o 0) as [->|No];[discriminate|clear -Hm T0 M0 No;nia]. }
 assert (SA:2^s<=a) by (clear -Hm T0 O1 Hsz;nia).
 assert (Sp:s<=pK ka) by (apply (Z.pow_le_mono_r_iff 2);[lia|lia|exact SA]).
 set (al:=2^(pK ka-s)).
 assert (Ha:a=2^s*al) by (unfold a,al;rewrite <-Z.pow_add_r by lia;f_equal;ring).
 apply Z.odd_spec in Od. destruct Od as (j & Hoj).
 assert (Ab:1024<=a) by (clear -EP Pq PB SA;lia).
 unfold exactOK. cbv zeta. fold X. split;[lia|].
 intro Sd2. rewrite (lin3v08_short.short_cost_form (PK ka) (PK ka) (PK ka) _
   (lin3e39_sz.chP ka ltac:(lia)) ltac:(lia)).
 set (P:=Z.of_nat (PK ka)) in *.
 set (E:=lin3e775_bill.shortE (PK ka) (24*X-c)).
 pose proof (lin3xh4_merge.even_form (PK ka) (24*X-c)) as Ef. fold E in Ef. fold X in Ef.
 replace (X*(24*X-c)) with (24*(X*X)-X*c) in Ef by ring.
 set (r:=Z.of_nat w-16-6*P-E). fold E.
 assert (Hr:15*r=15*Z.of_nat w-15*(6*P+16)-(480*(X*c)-11264*(X*X)-76)) by (unfold r;(clear - E Ef P PB Sp X;lia)).
 destruct (need_form ka b ltac:(lia)) as (de & Nn & HL & Db). cbv zeta in Nn,HL. change (4^Z.of_nat (PK ka)) with X in HL. fold P in Db.
 set (Lt:=Z.of_N (LpN (lin3xw2_room.topB b (2*PK ka+2)))) in *.
 set (nd:=Z.of_N (lin3xw2_room.needB b (2*PK ka+2))) in *.
 set (U:=lin3xw2_room.unitB b) in *.
 assert (Hn:3*nd=128*U*(X*X)-8+3*de) by (clear -Nn HL;lia).
 set (S:=6400*lin3e83_law.uK ka+360*P+1660+60*de).
 assert (SB:Z.abs S<=2^15*pK ka) by (unfold S;clear -Db U1 Pl Pe PB;lia).
 assert (Big:180*(rungMarg ka+3)+3*Z.abs S+480<=4*2^s) by (clear -SB EP MP Pq PB;lia).
 assert (Sa:Z.abs S<=a) by (clear -SA SB EP Pq PB;lia).
 pose proof (far_zero a X P (lin3e83_law.uK ka) m U de (Z.of_nat w) c r HX Hw Hc Hr Hsz M0 nd Ab Hn Sa) as FZ.
 pose proof (far_cut a X P (lin3e83_law.uK ka) m (2^s) o j al U de (Z.of_nat w) c r HX Hw Hc Hr Hm Hoj Ha (Z.lt_le_incl _ _ T0)) as FC.
 unfold dN in FZ,FC.
 assert (XX:64*(a*a)<=X) by (clear -HX Ab;assert (4<=a*a) by nia;nia).
 pose proof (marg_100 ka) as M100.
 assert (PA:P+100<=a) by (clear -Pe SA Pq PB EP;lia).
 assert (AA:a<=a*a) by (clear -Ab;nia).
 destruct (Z_lt_le_dec (nd-r) 0) as [Dn|Dp].
 - left. fold nd. rewrite P0. unfold r in FZ,Dn. clear -FZ Dn Db XX PA AA. lia.
 - right. replace (Z.of_nat w-4-(E+6*P+12)) with r by (unfold r;ring).
   assert (XXc:X*(15*c)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;clear -Sd2 XX AA Ab;lia).
   assert (R17:256*(X*X)-90*P-164<=15*r) by (clear -Hr XXc Wl;nia).
   split;[clear -R17 XX PA AA;nia|].
   assert (Edge:forall w',(P0K ka+2<=w')%nat -> forall cc,cc=2 \/ cc=5 -> rungMarg ka+3<=Z.abs (nd-r-cc*Z.of_N (LpN w'))).
   { intros w' W' cc Hcc. destruct (cut_form w' s S0 ltac:(unfold lin3e83_law.pK in Sp;(clear -Sp W';lia))) as (be & Hbe).
     pose proof (FC nd (Z.of_N (LpN w')) be cc Hn Hbe) as F. fold S in F. destruct Hcc as [-> | ->];(clear - Big F Lt P S X nd r; lia). }
   assert (L0:3*Z.of_N (LpN (P0K ka+2))=64*(a*a)-1).
   { pose proof (lin3e17_law.LpN_Z (P0K ka+2)) as Lz. rewrite Lz. replace (Z.of_nat (Datatypes.S (P0K ka+2)%nat)) with (3+pK ka) by (unfold lin3e83_law.pK;(clear;lia)).
     assert (F:4^pK ka=a*a) by (rewrite <-P0,lin3e93_sweep.p4_eq;reflexivity).
     rewrite Z.pow_add_r by (unfold lin3e83_law.pK;(clear;lia)). change (4^3) with 64. rewrite F. reflexivity. }
   assert (Tw:(P0K ka+2<=lin3xw2_room.topB b (2*PK ka+2))%nat) by (unfold lin3xw2_room.topB,PK;destruct b;(clear - Dp Sp nd r; lia)).
   destruct (lin3xs8_ladder.pick (rungMarg ka) (nd-r) (P0K ka+2) ltac:(clear - M100;lia) ltac:(clear -AA Big Dp FZ L0 PA SA XX;lia) (fun w' H=>Edge w' H 2 (or_introl eq_refl)) (lin3xw2_room.topB b (2*PK ka+2)-(P0K ka+2)))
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
 lin3xv3_num.dropsRearG (lin3xx5_walk.due k side four) k.
Definition mergeBand k j d (four side:bool) w :=
 let i:=mergeIndex four j in let t:=mergeAge four d in
 if four then w=produced k j d /\ lin3xx5_lift.exactOK k side (lin3e701_range.deficit k i (2+t)) w
 else lin3xu9_lift.gapSize k w /\ (11*2^pK k<=75*Yq k i (2+t))%Z.
Theorem merge_tail o n Q (four side:bool) w (R:list run) :
 let k:=level n in let m:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=mergeHead four m in let t:=mergeAge four d in let i:=mergeIndex four j in
 let a:=trailIndexO k o h in let u:=turnsLeftO o (S n) h in
 let left:=restAt k o (cntA (S n) o) h (Lres (S n)) in
 first_dateO o k<=Q -> 2*m+12<=cntA (S n) o -> fitsK k (pairBase k o m+10) ->
 stopSpec k j d (if four then MergeFour else MergeTwo) ->
 mergeBand k j d four side w -> lin3e448_cross.arrival_data k i t ->
 exists v vs g p rest Rt dst,lin3e448_cross.before_merge k i t w left (den R 0inf) -[tm]->+ dst /\
  (L6K k<=v)%N /\ lin3e707_token.broad k v /\ shortRear k four side vs g p rest Rt R /\
  lin3f11_walk.seriesW k v t (tailSeedO o (S n)+1) u
    (trlO k (i0K k+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) /\
  tailAtO o n (Lres (S n)) h a t v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros k m j d h t i a u left L Room Fit Test Band Data.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (Stop:enables k i t /\ ~lin3e221_full.mergeOK k i t).
 { destruct four;[exact (proj2 (proj2 (proj2 Test)))|exact (proj2 Test)]. }
 destruct (merge_series o n Q four L Room (proj1 Stop) (proj2 Stop))
   as ((A4 & X & Ex & P2 & Ei) & (V2 & V1 & Cap) & Trail).
 fold k m j d h t i a in A4,X,Ex,P2,Ei,V2,V1,Cap,Trail.
 assert (Price:lin3xx5_lift.basePay k side four (lin3e701_range.deficit k i (2+t)) w).
 { destruct four.
   - destruct Band as (-> & B). pose proof Test as (_ & M2 & E4 & _).
     exact (conj (lin3ya5_lift.produced_gap k j d K M2 E4) B).
   - destruct Band as (Gs & Lo).
     exact (conj Gs (lin3xu9_site.merge_window k i t K ltac:(rewrite <-Ei;exact Ex) (proj1 Stop) Lo)). }
 destruct (lin3xx5_lift.base_read k side four i t K V2 Data left w R Price)
   as (jj & _ & v & vs & g & p & rest & Rt & Bs & _ & Pay & Bv & Rear & HB & Gap & Path).
 assert (Ea:a<=pairBase k o m+10 /\ 2*h+4<=cntA (S n) o /\ 1<=t).
 { clear -X Room. unfold h,t,mergeAge,mergeHead,pairBase,firstIndex in *. destruct four;repeat split;lia. }
 destruct Ea as (Ea & N & T).
 pose proof (lin3e326_tokens.hidden_trail k (pairBase k o m+10) a t v (lin3e20_zone.trailRuns (vs++[g]) Rt)
    left Bs (g+2)%N Rt K Fit (conj A4 Ea) T) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 specialize (Start V1 Cap HB ltac:(lia) ltac:(replace (g+2-2)%N with g by lia;exact Gap)).
 destruct (lin3xm9_tail.finish_merge o n (Lres (S n)) h t v _ _ A4 X N T Ex P2 Pay Start)
   as (dst & Run & End).
 exists v, vs, g, p. exists rest, Rt, dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 exact (conj Pay (conj Bv (conj Rear (conj (proj1 (Trail v Pay)) End)))).
Qed.
End lin3ya5_site.
