From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e232_to_e493_land e246_to_h10_exit e259_to_i38_budget
 e30_to_e40_chk e445_to_i49_final e491_to_e706_join e499_to_e512_hit e648_to_x93_return e674_to_i47_put e697_to_h22_four e725_space_to_space
 e734_to_x03_tape e774_to_xf2_cut ex6u_to_xb1_scan ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xy2_mid f17_to_h93_rows i03_to_zf0_contact
 i42_to_xy3_slot x07_to_x29_debris x11_to_xt2_root x11_to_xv9_layers x28_to_ya7_exit.
From L3 Require lin3e9_unit lin3x32_rootp.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e35_kap.
Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e41_tow lin3e221_loop.
Import lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit lin3ya7_step.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
(* The root laws of a line level.
   law_slot : any root whose row lies in a slot (dates ready, arrival rootPart, slot, first price tags); instances law_ordinary, law_empty, law_second
   (Low and High at C = 1 mod 4). law_lean : the lean root, its foot is the debris; so the rows above it may be any links. *)
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Lemma marker_near CR : markerAt 2 CR<=CR/2+1.
Proof. unfold lin3e259_index.markerAt. pose proof (Nat.div_mod CR 2 ltac:(discriminate)). pose proof (Nat.div_mod (CR+1) 2 ltac:(discriminate)). pose proof (Nat.mod_upper_bound CR 2 ltac:(discriminate)). pose proof (Nat.mod_upper_bound (CR+1) 2 ltac:(discriminate)). lia. Qed.
(* first tags from the prices one date earlier *)
Lemma tags_first n C h : 7<=level n -> h<=C -> (forall j,j<h -> (valueAt (d0 n) (r0 n) C j<=lin3e9_unit.AP (upn n))%Z) -> lin3e725_tag.pricesFit (d0 n) (r0 n) (S C) h.
Proof. intros K H A. exact (lin3e725_tag.tags_before (d0 n) (r0 n) C h (pl0 n K) H A). Qed.
Lemma tags_layers n CR L h : CR<=L -> lin3v13_scan.guardsV (d0 n) (r0 n) CR h (S (L-CR)) -> lin3e725_tag.pricesFit (d0 n) (r0 n) CR h.
Proof. intros _ G. pose proof (proj1 (proj2 (proj2 (G 0 (Nat.lt_0_succ _))))) as H. cbn [lin3e716_iter.savedCount] in H. rewrite Nat.add_0_r in H. exact H. Qed.
Theorem law_slot n m CR v f : lin3x08_ready.rootReady n CR -> lin3w09_root.rootPart n m CR v -> lin3i42_link.botOKG (upn n) (FE,3) v -> lin3x07_lend.frontV v=f ->
 lin3e725_tag.pricesFit (d0 n) (r0 n) CR (markerAt 2 CR) -> rootLaw n m CR (markerAt 2 CR) (slotRuns (upn n) v) f.
Proof.
 intros Rd Rp Sl Fr Tg. split;[exact Rd|]. split;[exact (marker_near CR)|]. split;[exact Tg|]. split.
 - intros FbN ws X c H. destruct (Rp FbN ws X c H) as (c1 & R & A). exists c1. split;[exact R|exact A].
 - rewrite <-Fr. exact (foot_slot n CR (markerAt 2 CR) v (marker_near CR) Sl).
Qed.
Theorem law_ordinary n m t0 L : t0<=3 -> 7<=level n -> level n<=16*m+43 -> lin3x07_site.rootDatesV n (cutDate m t0) -> (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 cutDate m t0<=L -> (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z ->
 rootLaw n m (cutDate m t0) (markerAt 2 (cutDate m t0)) (slotRuns (upn n) (cutRow n m t0)) (lin3x32_line.slotFront t0,3).
Proof.
 intros T K HD RD Room Late Zero. pose proof (lin3x08_ready.ready_ordinary n _ K RD) as Rd. destruct RD as (Lim & _).
 pose proof (lin3x08_plug.root_ready n m t0 T K HD Lim Room Rd) as Rp.
 assert (EC:cutDate m t0=S (4*m+11+t0)) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (Lm:forall Q,Q<=4*m+11+t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) by (intros Q H;apply Lim;rewrite EC;clear - H;lia). clear Lim Room.
 assert (H:(lin3i42_link.botOKG (upn n) (FE,3) (cutRow n m t0) /\ lin3x07_lend.frontV (cutRow n m t0)=(lin3x32_line.slotFront t0,3)) /\ lin3v13_scan.guardsV (d0 n) (r0 n) (cutDate m t0) (markerAt 2 (cutDate m t0)) (S (L-cutDate m t0))).
 { rewrite EC in Rd,Late |- *. destruct t0 as [|[|[|[|t0]]]];[| | | |exfalso;clear - T;lia].
   - replace (4*m+11+0) with (4*m+11) in * by (clear;lia). exact (conj (lin3x15_rootz.root_slot n m K Lm) (lin3x15_rootz.root_layers n m L K Rd Lm Late Zero)).
   - replace (4*m+11+1) with (4*m+12) in * by (clear;lia). exact (conj (lin3x32_rootp.root_slot n m K Lm) (lin3x32_rootp.root_layers n m L K Rd Lm Late Zero)).
   - replace (4*m+11+2) with (4*m+13) in * by (clear;lia). exact (conj (lin3x14_rootg.root_slot n m K Lm) (lin3x14_rootg.root_layers n m L K Rd Lm Late Zero)).
   - replace (4*m+11+3) with (4*m+14) in * by (clear;lia). exact (conj (lin3x17_rootq.root_slot n m K Lm) (lin3x17_rootq.root_layers n m L K Rd Lm Late Zero)). }
 destruct H as ((Sl & Fr) & G). exact (law_slot n m _ _ _ Rd Rp Sl Fr (tags_layers n _ L _ Late G)).
Qed.
Theorem law_empty n m t0 : 7<=level n -> level n<=16*m+43 -> t0=0 \/ t0=2 -> lin3x31_empty.emptyRootAt n m t0 -> (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 rootLaw n m (S (cutDate m t0)) (markerAt 2 (S (cutDate m t0))) (slotRuns (upn n) (lin3x31_empty.emptyRow n m t0)) (lin3x31_line.emptyFront t0,3).
Proof.
 intros K HD T0 Em Room. pose proof (lin3x31_empty.empty_ready n m t0 K T0 Em) as Rd. pose proof (lin3x31_empty.root_empty n m t0 K HD T0 Em Room) as Rp.
 assert (Sl:lin3i42_link.botOKG (upn n) (FE,3) (lin3x31_empty.emptyRow n m t0) /\ lin3x07_lend.frontV (lin3x31_empty.emptyRow n m t0)=(lin3x31_line.emptyFront t0,3)).
 { destruct T0 as [->| ->];[exact (lin3x31_guard.empty_slot0 n m K Em)|exact (lin3x31_guard.empty_slot2 n m K Em)]. }
 refine (law_slot n m _ _ _ Rd Rp (proj1 Sl) (proj2 Sl) _).
 pose proof (lin3x31_empty.even_date m t0 T0) as Ev. rewrite (lin3x31_empty.mark_next _ Ev).
 assert (C1:1<=cutDate m t0/2) by (apply (Nat.div_le_lower_bound _ 2 1);unfold lin3x03_mid.cutDate;clear;lia).
 pose proof (Nat.Div0.mul_div_le (cutDate m t0) 2) as Hh.
 apply (tags_first n _ _ K);[clear - C1 Hh;lia|]. intros j J.
 exact (lin3x31_guard.under_all n (cutDate m t0) K (proj1 (proj2 (proj2 Em))) j ltac:(clear - J;lia)).
Qed.
(* Low / High at C = 1 mod 4 : arrival and slot as their files give them, value at the marker at most 4X *)
Theorem law_second n m v f : 7<=level n -> lin3x08_ready.rootReady n (S (4*m+13)) -> lin3w09_root.rootPart n m (S (4*m+13)) v -> lin3i42_link.botOKG (upn n) (FE,3) v -> lin3x07_lend.frontV v=f ->
 (valueAt (d0 n) (r0 n) (4*m+13) (markerAt 2 (4*m+13))<=4*4^Z.of_nat (upn n))%Z ->
 rootLaw n m (S (4*m+13)) (markerAt 2 (S (4*m+13))) (slotRuns (upn n) v) f.
Proof.
 intros K Rd Rp Sl Fr Low. refine (law_slot n m _ _ _ Rd Rp Sl Fr _). rewrite lin3x14_rootg.mark_s. rewrite lin3x14_rootg.mark_c in Low.
 apply (tags_first n _ _ K);[clear;lia|]. intros j J.
 destruct (lin3h70_root.bottom_readyL true (level n) (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (D & _ & Cap & _).
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 n) (r0 n) (4*m+13) j (4*m+13) (2*m+7) D Cap ltac:(clear - J;lia) ltac:(clear;lia) (le_n _) ltac:(clear - J;lia)) _).
 pose proof (proj1 (lin3e38_lvl.regPL (level n) 1 ltac:(clear - K;lia))) as S9. change (lin3e38_lvl.PL (level n) 1) with (upn n) in S9.
 pose proof (lin3h78_wide.ap_form (upn n) (lin3e38_lvl.regPL (level n) 1 ltac:(clear - K;lia))) as A. rewrite A.
 pose proof (lin3w09_rect.four_big (upn n) ltac:(clear - S9;lia)) as F.
 revert Low F S9. generalize (valueAt (d0 n) (r0 n) (4*m+13) (2*m+7)) (4^Z.of_nat (upn n))%Z (upn n). clear. intros. lia.
Qed.
Theorem law_lean n m : 7<=level n -> level n<=16*m+43 -> lin3x10_leanroot.leanRootAt n m ->
 (8*4^Z.of_nat (upn n)<valueAt (d0 n) (r0 n) (4*m+12) (markerAt 2 (4*m+12))<=9*4^Z.of_nat (upn n))%Z -> (forall Q,Q<4*m+12 -> lin3h05_origin.roomAtO true n Q) ->
 exists Br,rootLaw n m (S (4*m+12)) (S (4*m+12)/2) Br (FV,3).
Proof.
 intros K HD LR Band Room. pose proof (lin3x10_leanroot.lean_ready n m K LR) as Rd. destruct (lin3x29_guard.lean_debris n m K LR Band) as (Dg & Y3 & Ed).
 eexists. split;[exact Rd|]. split;[apply Nat.le_add_r|]. split;[|split].
 - rewrite (lin3x29_guard.half_s m). apply (tags_first n _ _ K);[clear;lia|]. exact (lin3x29_guard.lean_prices n m K LR).
 - intros FbN ws X c H. destruct (lin3x10_leanroot.root_lean n m K HD LR Room FbN ws X c H) as (c1 & R & A). exists c1. split;[exact R|].
   unfold lin3x10_root.atRefusalG in A. rewrite Ed in A. exact A.
 - pose proof (foot_lean n (S (4*m+12)) (S (4*m+12)/2) _ _ K (Nat.le_add_r _ 1) Dg) as Ft. rewrite Y3 in Ft. exact Ft.
Qed.
