(* lin3yb7_w_yb9_near (stage lin3yb9): A ROW OF THE LINE ONE SHORT OF ITS DEADLINE (S u = D), FROM ITS RECTANGLE.  The laws over any row are lin3xz1's; here the premises for a line deck, and the form lin3yb1's list of rows consumes.
   nearGives d r h u v S0 nx : passM (a row under its deadline), raiseM (one visit more, no date before the deadline asked), the walk at D = S u with exit nx false, the walk at S D with exit nx true, marker 0 saved or spent.
     lin3yb7_w_yb1_kindT.rowGivesN asks endM and keepM instead: both want S u < D for a row with a rear, so no one-short row can have them.
   slot_near  : a slot with a visit, read from FE / KV (front f) and from F1 (front f1) gives nearGives with nx = nearNx f f1.
   near_missed : AP < price < toll, both parities;   near_odd : odd date, price <= AP;   near_two : date 2 mod 4, 15 A <= 352 X;   near_strip : even dates on the strips.
   near_low : price <= AP: a law, or lowZero (date 0 mod 4 and 15 A <= 352 X, the carrying row, or 399.9 X < 15 A <= 472 X, the cell).   near_any : any unpaid price.
   The date enters by lin3xy9_clock.readyAt and lin3yb7_w_xz5_price.farAt only (no 8 k + 400 <= h).   No level, no cap, no width, no test, no step bound. *)
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
From L3 Require lin3xz4_row lin3xz4_num lin3yb7_w_xz5_price lin3xy9_clock lin3e695_turn lin3v13_scan lin3e766_view lin3xz0_layer lin3xy4_walk lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
From L3 Require lin3xx7_slot lin3xx6_route lin3yb7_w_xz1_line lin3xz6_carry lin3yb7_w_xz6_cell lin3yb1_carry lin3yb7_w_yb1_bare lin3yb7_w_xz0_carry lin3e769_ready lin3e230_cost lin3e582_route lin3h32_line lin3x93_route lin3e768_prior lin3e583_block lin3e566_core lin3e768_pass lin3f34_rows lin3xi2_spent lin3e525_tick lin3e271_full lin3xz1_walk lin3xz1_saved lin3xz1_miss lin3xz1_far lin3xz1_plain lin3xz1_spent lin3xz1_strip lin3xz1_band lin3yb7_w_xz3_adic lin3xz3_band lin3yb7_w_xz5_adic lin3e767_fund lin3e767_walk lin3e566_stream lin3xu8_good lin3e645_wide lin3e722_gap lin3e288_reserve lin3e772_rich lin3e40_w4 lin3e771_walk lin3e664_prefix lin3e695_edge lin3e672_lean lin3e666_tail lin3e674_clock lin3e774_inside lin3e774_residue lin3e34_tr lin3e581_range lin3xe2_row lin3yb7_w_yb1_tied lin3i49_form lin3e323_base lin3e570_block lin3e647_price lin3e775_seed lin3e669_align.
From L3 Require Import lin3e716_turn lin3i38_kept lin3e716_rear lin3e318_three lin3i36_visit lin3i38_kept lin3e551_read lin3e594_prefix lin3e570_quiet.
From L3 Require Import lin3xy2_tape lin3yb7_w_xy2_rows lin3e570_row.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation front := lin3f27_link.front.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation raiseM := lin3yb7_w_yb1_tied.raiseM.
Local Notation tm := lin3r_rules.tm.
Definition nearNx (f f1:front) : bool->front->front := fun b fr=>if b then f else lin3xz1_walk.edgeF f f1 fr.
Definition nearGives (d:ldat) (r:Z) (h u0:nat) (S0:list run->list run) (nx:bool->front->front) : Prop := forall v,
 passM d r h u0 (S u0) v (Some S0) /\ raiseM d r u0 (S u0) v (Some S0) /\ linkM false d r u0 (S u0) (S u0) v (Some S0) (nx false) /\
 (((valueAt d r (S u0) 0<=AP (dP d))%Z \/ spentMark d r (S u0)) -> linkM true d r u0 (S u0) (S (S u0)) v (Some S0) (nx true)).
(* what a list of rows consumes, from the row's date on *)
Definition carryPassM (d:ldat) (r:Z) (h u:nat) v (S0:list run->list run) : Prop := forall A R0 t c w T',visitsV (dP d) (rowIn d r) (S u) A -> overV A d r R0 h t c ->
 lin3e672_lean.walks (Pnx (dP d)) (lin3e570_ready.childClock d r h) [] (runsZ (Pnx (dP d)) t R0) w T' ->
 exists T post dst,c -[tm]->* dst /\ A T (S u) post dst /\ runsZ (dP d) post T=runM d r u (S u) v (Some S0) (runsZ (Pnx (dP d)) w T').
Definition nearRowGives (cy:bool) (d:ldat) (r:Z) (h u:nat) v (S0:list run->list run) (nx:bool->front->front) : Prop :=
 (cy=false -> passM d r h u (S u) v (Some S0)) /\ (cy=true -> carryPassM d r h u v S0) /\ raiseM d r u (S u) v (Some S0) /\ linkM false d r u (S u) (S u) v (Some S0) (nx false) /\
 (((valueAt d r (S u) 0<=AP (dP d))%Z \/ spentMark d r (S u)) -> linkM true d r u (S u) (S (S u)) v (Some S0) (nx true)) /\ (cy=true -> forall b fr,nx b fr<>FV).
Lemma two_date x : x mod 4=2 -> 13<=x -> x=S (thirdDate (lin3e565_tail.thirdLength x)).
Proof. intros M H. unfold thirdDate,lin3e565_tail.thirdLength. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. Qed.
Lemma even4 x : x mod 4=0 -> x mod 2=0.
Proof. intro M. pose proof (Nat.div_mod_eq x 4). replace x with (2*(x/4)*2) by lia. apply Nat.Div0.mod_mul. Qed.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Hypothesis K : 9<=ka<=ka.
Hypothesis I : i+5<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Q : q<=3.
Hypothesis Rdy : lin3xy9_clock.readyAt ka (S i) u.
Hypothesis Far : lin3yb7_w_xz5_price.farAt ka i u.
Hypothesis U13 : 13<=u.
Hypothesis money : (dM d<y)%Z.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Viab := lin3yb7_w_xy2_lean.Vi d W xs h q R.
Let Rg := lin3yb7_w_xy2_lean.RA d W xs h q R.
Let Szs := lin3yb7_w_xy2_lean.sizes d W xs h q R.
Let Prem : lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r (S i) u (S u) /\ (forall a,1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S u).
Proof.
 refine (lin3yb7_w_xz1_line.line_premises ka i d W xs u K7 ltac:(clear - I;lia) El Ek Ep _ Ra Li Co Dh Rdy). replace (u-1) with (8+4*h+q) by (unfold thirdDate;clear;lia). exact R.
Qed.
Lemma Plain : lin3e725_tag.plainRow d r. Proof. exact (proj1 (proj2 Prem)). Qed.
Lemma ready : lin3e729_row.readyRow d r (S i) u (S u). Proof. exact (proj1 (proj2 (proj2 (proj2 Prem)))). Qed.
Lemma marked : lin3e695_turn.markedFrom d r u. Proof. destruct (ready (Nat.lt_succ_diag_r u)) as (_ & _ & _ & _ & _ & Mk). exact Mk. Qed.
Lemma durable : lin3e665_align.durable d r u. Proof. destruct (ready (Nat.lt_succ_diag_r u)) as (_ & _ & _ & Du & _). exact Du. Qed.
Lemma clear_up : lin3f56_lean.clearOK d r (S u). Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 Prem))))). Qed.
Lemma early1 a : 1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a). Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 Prem)))) a). Qed.
Lemma kap1 : (0<=dkap d)%Z. Proof. exact (proj1 (proj2 (proj2 Prem))). Qed.
Lemma sizes1 : 976<=P /\ (AP P=8*X-3*Z.of_nat P-12)%Z /\ (3*tollL P=32*X-9*Z.of_nat P-20)%Z /\ (65536*(Z.of_nat P+2)<X)%Z /\ (AP P<tollL P)%Z.
Proof.
 destruct Szs as (A & B & C). pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as T. split;[exact C|]. split;[exact A|]. split;[exact T|]. split;[exact B|]. clear - A B T. lia.
Qed.
Lemma keeps a : lin3e716_iter.canKeep d r (S u+a) (lin3e716_iter.savedCount d r (S u) (u/2) a).
Proof. exact (lin3e766_growth.restart_visits d r (S i) u Viab El Ra durable marked money a). Qed.
Lemma digits1 : lin3e716_turn.digitOK d r (S u).
Proof. pose proof (keeps 0) as (_ & _ & _ & Dg & _). rewrite Nat.add_0_r in Dg. exact Dg. Qed.
Lemma wind : lin3xu2_seed.windowed P (dh d) y.
Proof.
 pose proof (marked u (u/2) (le_n _) (le_n _)) as A. change (valueAt d r u (u/2)) with y in A. rewrite Fh,Fc in A.
 pose proof (lin3xw4_res.row_windowed ka i y K7 ltac:(clear - I;lia) A) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i K7 ltac:(clear - I;lia)),<-Ep in H. exact H.
Qed.
Lemma scales : 2<=dh d /\ 3*dh d+4<=P.
Proof. pose proof (lin3xw4_row.row_scale ka i K7 ltac:(clear - I;lia)) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i K7 ltac:(clear - I;lia)),<-Ep in H. exact H. Qed.
(* FROM A SLOT TO THE ROW *)
Definition visits1 (Sl:list run->list run) : Prop := forall A T z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) (S u) A -> A T u z c -> lin3e729_caller.returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (afterPasses d r (S u) (u/2) (S u) (Sl T)) (S u) [] dst.
Lemma pass_near v S0 : visits1 S0 -> passM d r h u (S u) v (Some S0).
Proof.
 intros Vs A T0 t c V O. pose proof V as (F & Flat & Walk).
 pose proof (flexible_over A d r F T0 h t c (runsZ (Pnx (dP d)) t T0) [] O eq_refl) as (z & Ov & Start).
 set (R1:=runsZ (Pnx (dP d)) t T0) in *. destruct Ov as (Pz & Ez & Et).
 destruct (risesK d r (thirdDate h) _ z q false 0 Q (lin3yb7_w_xy1_one.fund_rect d r W xs h q _ R (lin3yb7_w_xy1_orbit.half2 _ _) eq_refl Q) Pz Ez) as (w & Act & Pw & Tw & Vw).
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R1 u w c1).
 { destruct q as [|q0].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|]. rewrite Nat.add_0_r. exact Start.
   - destruct (Flat R1 (thirdDate h) z c (S q0) false 0 w ltac:(clear;lia) ltac:(clear;lia) Start Act) as (c1 & Run & Nx).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Nx]. }
 destruct Mid as (c1 & Run1 & Start1).
 assert (Vis:visible w=returnFields d r u) by (rewrite (lin3i49_form.ret_cut d r h q ltac:(clear - Q;lia));exact Vw).
 rewrite Et in Tw. assert (Rt:lin3e729_caller.returnedRow d r u w []) by exact (conj Pw (conj Vis Tw)).
 destruct (Vs A R1 w c1 F Walk Start1 Rt) as (dst & Run2 & End). exists (afterPasses d r (S u) (u/2) (S u) (S0 R1)),(@nil lev),dst.
 split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact End|reflexivity].
Qed.
Lemma raise_near v S0 : (y<tollL P)%Z -> raiseM d r u (S u) v (Some S0).
Proof.
 intros Cheap T. exists (@nil lev),(afterPasses d r (S u) (u/2) (S (S u)) (S0 T)). split;[|reflexivity].
 apply (lin3e771_walk.next_pass d r (S u) (u/2) (S u) (S0 T) Viab Ra Li (le_n _)).
 - destruct (lin3e664_prefix.usable d r u Viab) as (M & Good & _). destruct (lt_dec (wideMarker d r u) (u/2)) as [A|A].
   + exfalso. exact (proj1 (Z.lt_nge _ _) Cheap (proj1 (lin3e695_edge.first_iff d r u Viab Ra) (or_introl A))).
   + replace (u/2) with (wideMarker d r u) by (clear - M A;lia). exact Good.
 - exact keeps.
Qed.
Theorem slot_links S0 f f1 : (y<tollL P)%Z -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg f S0) -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg f1 S0) ->
 lin3e725_tag.pricesFit d r (S u) (u/2) -> forall v,raiseM d r u (S u) v (Some S0) /\ linkM false d r u (S u) (S u) v (Some S0) (nearNx f f1 false) /\
 (((valueAt d r (S u) 0<=AP P)%Z \/ spentMark d r (S u)) -> linkM true d r u (S u) (S (S u)) v (Some S0) (nearNx f f1 true)).
Proof.
 intros Tl RE R1 Tg v. pose proof sizes1 as (Big & _). pose proof U13 as U0. split;[exact (raise_near v S0 Tl)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R0').
   exact (lin3xz1_walk.zero_walk d r u Big ltac:(clear - U0;lia) Tg S0 f f1 mg fr lo hi (RE mg R0 R0') (R1 mg R0 R0') R0 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
 - intros Mk mg fr lo hi Mg Nf _ L1 L2. destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R0'). destruct Mk as [Sv|Sp].
   + assert (W0:0<wideMarker d r (S u)) by exact (lin3yb7_w_xy2_lean.mark_pos d xs (S (S u)) ltac:(clear - U0;lia) Sv).
     exact (lin3xz1_saved.saved_raised d r u (S i) Plain ready ltac:(clear - U0;lia) money Tg W0 S0 f mg fr lo hi Big clear_up (RE mg R0 R0') R0 R0' (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
   + exact (lin3xz1_walk.raised_walk d r u Big ltac:(clear - U0;lia) Tg Plain Ra Li clear_up digits1 S0 f mg fr lo hi (RE mg R0 R0') Sp (Nf eq_refl) R0 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
Qed.
Theorem slot_near S0 f f1 : (y<tollL P)%Z -> visits1 S0 -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg f S0) -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg f1 S0) ->
 lin3e725_tag.pricesFit d r (S u) (u/2) -> nearGives d r h u S0 (nearNx f f1).
Proof. intros Tl Vs RE R1 Tg v. split;[exact (pass_near v S0 Vs)|exact (slot_links S0 f f1 Tl RE R1 Tg v)]. Qed.
Definition someLaw : Prop := exists S0 nx,nearGives d r h u S0 nx.
(* ---- MISSED ROWS *)
Theorem band1 : u mod 2=0 -> (AP P<y)%Z -> (100*y<867*X)%Z -> lin3xz3_band.bandRow d r u (S i) (lin3yb7_w_xz3_adic.floorR ka i).
Proof.
 intros Ev Lo Hi. pose proof U13 as U49. pose proof sizes1 as (Big & Ap & _ & Sp & _). destruct scales as (H2 & _).
 unfold lin3xz3_band.bandRow. cbv zeta. change (rowPrice d r u) with y.
 split;[exact Rg|]. split;[exact Plain|]. split;[exact kap1|]. split;[exact ready|]. split;[lia|]. split;[exact money|]. split;[exact Lo|]. split;[exact Hi|]. split;[|exact early1].
 split;[exact Ev|]. split;[exact H2|]. split.
 { unfold lin3yb7_w_xz3_adic.floorR. pose proof Dh as A. clear - A. lia. }
 split;[exact wind|].
 exact (lin3yb7_w_xz5_adic.deck_adicAt ka i d r K7 I (proj1 Viab) El Ek Ep u Far).
Qed.
Theorem near_missed : (AP P<y)%Z -> (y<tollL P)%Z -> someLaw.
Proof.
 intros Lo Hi. pose proof U13 as U49. pose proof sizes1 as (Big & Ap & Ft & Sp & _). pose proof Rg as RA. pose proof Plain as Pl.
 destruct (Z_lt_ge_dec (100*y) (867*X)) as [B|B].
 - destruct (Nat.eq_dec (u mod 2) 0) as [Ev|Ev].
   + pose proof (band1 Ev Lo B) as H. eexists. eexists. apply (slot_near (lin3xz3_band.bandSlot (lin3yb7_w_xz3_adic.floorR ka i) d r u) (lin3xz3_band.bandFront P y u) (lin3xz3_band.bandFront P y u) Hi).
     * intros A T z c Fl Wk St Rt. exact (lin3xz3_band.band_visit d r u (S i) _ H A (S u) T z c Fl Wk ltac:(lia) St Rt).
     * intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz3_band.band_slot d r u (S i) _ H mg R0 R1)).
     * intros mg R0 R1. exact (lin3xz1_band.band_read1 d r u (S i) _ H mg R0 R1).
     * exact (lin3xz1_band.band_tags d r u (S i) _ H).
   + assert (H:lin3xz1_miss.missDate d r u (S i)).
     { unfold lin3xz1_miss.missDate. cbv zeta. change (rowPrice d r u) with y. split;[exact RA|]. split;[exact Pl|]. split;[exact kap1|]. split;[exact ready|]. split;[lia|]. split;[lia|]. split;[exact money|]. split;[exact Lo|]. split;[lia|]. split;[intro E;exfalso;exact (Ev E)|exact (conj early1 clear_up)]. }
     eexists. eexists. apply (slot_near (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)) (lin3xv4_link.leanFront u) (lin3xz1_miss.missF1 u) Hi).
     * intros A T z c Fl Wk St Rt. exact (lin3xz1_miss.miss_visit d r u (S i) H A T z c Fl Wk St Rt).
     * intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_miss.miss_read d r u (S i) H mg R0 R1)).
     * intros mg R0 R1. exact (lin3xz1_miss.miss_read1 d r u (S i) H mg R0 R1).
     * exact (lin3xz1_miss.miss_tags d r u (S i) H).
 - assert (H:lin3xz1_far.farDate d r u (S i) (lin3xz4_num.fr ka i)).
   { unfold lin3xz1_far.farDate. cbv zeta. change (rowPrice d r u) with y. split;[exact RA|]. split;[exact Pl|]. split;[exact kap1|]. split;[exact ready|]. split;[lia|]. split;[lia|]. split;[exact money|]. split;[lia|].
     split;[exact (lin3yb7_w_xz5_price.deck_under ka i d r u K7 I (proj1 Viab) El Ek Ep Far Hi)|]. split;[rewrite Ep;exact (lin3yb7_w_xz5_price.line_floor ka i K7 I)|exact (conj early1 clear_up)]. }
   eexists. eexists. apply (slot_near (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)) (lin3xv4_link.leanFront u) (lin3xz1_miss.missF1 u) Hi).
   * intros A T z c Fl Wk St Rt. exact (lin3xz1_far.far_visit d r u (S i) _ H A T z c Fl Wk St Rt).
   * intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_far.far_read d r u (S i) _ H mg R0 R1)).
   * intros mg R0 R1. exact (lin3xz1_far.far_read1 d r u (S i) _ H mg R0 R1).
   * exact (lin3xz1_far.far_tags d r u (S i) _ H).
Qed.
(* ---- PRICE AT MOST AP; the rows from i = 2 on (every one-short unpaid row of the line has 3 <= i, lin3xy9_far.near_rows) *)
Lemma law_row cy : cy=false -> someLaw -> exists v S0 nx,nearRowGives cy d r h u v S0 nx.
Proof.
 intros Ec (S0 & nx & G). exists (lin3e729_caller.returnFields d r u),S0,nx. destruct (G (lin3e729_caller.returnFields d r u)) as (A & B & C & D). split;[intros _;exact A|]. split;[intro H;rewrite Ec in H;discriminate|].
 split;[exact B|]. split;[exact C|]. split;[exact D|]. intro H. rewrite Ec in H. discriminate.
Qed.
Hypothesis I2 : 2<=i.
Lemma positive1 : (0<=y)%Z.
Proof. pose proof (Nat.Div0.mul_div_le u 2) as A. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 Viab))))) (lin3e669_align.floor_value d r u (u/2) Viab ltac:(clear - A;lia))). Qed.
Lemma stop1 : lin3e647_price.priceStop d r (S u) u.
Proof.
 split;[clear;lia|]. split;[right;exact money|]. intros a A. apply (lin3e570_block.price_bounds d r a). apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in A;[clear - A;lia|].
 apply Nat.Div0.div_le_mono. clear - A. lia.
Qed.
Definition lowZero : Prop := (y<=AP P)%Z /\ u mod 4=0 /\ ((15*chargeAt P y<=352*X)%Z \/ (3999*X<150*chargeAt P y /\ 15*chargeAt P y<=472*X)%Z).
Hypothesis Cap : (y<=AP P)%Z.
Lemma toll1 : (y<tollL P)%Z. Proof. pose proof sizes1 as (_ & _ & _ & _ & T). lia. Qed.
Lemma plain1 : lin3xz1_plain.plainDate d r u (S i).
Proof.
 pose proof U13 as U49. unfold lin3xz1_plain.plainDate. cbv zeta. change (rowPrice d r u) with y.
 split;[exact Rg|]. split;[exact Plain|]. split;[exact ready|]. split;[lia|]. split;[exact Cap|]. split;[exact toll1|exact (conj early1 clear_up)].
Qed.
Theorem near_odd : u mod 2=1 -> someLaw.
Proof.
 intro Od. pose proof plain1 as H. eexists. eexists. apply (slot_near (lin3xz1_plain.oddSlot d r u) (lin3xe2_row.lowFront u) (lin3xz1_plain.oddF1 u) toll1).
 - intros A T z c Fl Wk St Rt. exact (lin3xz1_plain.odd_visit d r u (S i) H Od A T z c stop1 Fl Wk St Rt).
 - intros mg R0 R1. exact (lin3xz1_plain.odd_E d r u (S i) H Od mg R0 R1).
 - intros mg R0 R1. exact (lin3xz1_plain.odd_F1 d r u (S i) H Od mg R0 R1).
 - exact (lin3xz1_plain.tags_half d r u (S i) H).
Qed.
Theorem row_train : (15*chargeAt P y<=352*X)%Z -> lin3e774_inside.trainPrice d y.
Proof.
 intro Ch. split;[exact positive1|]. split;[exact Ch|]. intro Mi. pose proof (marked u (u/2) (le_n _) (le_n _)) as Dg. change (valueAt d r u (u/2)) with y in Dg.
 pose proof Fh as F1'. pose proof Fc as F2'. pose proof (lin3xu0_row.row_size ka i K7 ltac:(clear - I;lia)) as Sz. rewrite <-Ep in Sz. rewrite F1',F2' in Dg. rewrite F1'. rewrite <-Sz in Mi|-*.
 clear Ch Cap. revert Dg Mi. generalize y. intros y0 Dg Mi. pose proof I2 as G2. pose proof I as G5. clear - G2 G5 Dg Mi K7. destruct i as [|[|i0]];[exfalso;lia|exfalso;lia|].
 destruct (lin3e645_wide.all_width ka i0 K7 ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
 exact (lin3xu8_good.profile_good ka i0 _ ltac:(lia) ltac:(lia) ltac:(lia) Dg Mi).
Qed.
Lemma room1 : u mod 4=2 -> (15*chargeAt P y<=352*X)%Z -> (lin3e34_tr.MRof P (rowPrice d r u)<=Z.of_N (lin3e767_fund.slotFee d r u)-4)%Z.
Proof.
 intros M Ch. pose proof U13 as U49. pose proof Rg as RA. pose proof Plain as Pl. destruct (ready ltac:(lia)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof early1 as Ea. set (h0:=lin3e565_tail.thirdLength u).
 assert (Eu:u=S (lin3e565_seed.thirdDate h0)).
 { exact (two_date u M U49). }
 set (x:=u) in *. clearbody x. unfold thirdDate in Eu.
 assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r h0)).
 { destruct (lin3i49_form.token_row d r h0 RA (proj1 (proj2 Pl)) L2 ltac:(intros a Ha;unfold lin3e565_seed.thirdDate in Ha;apply Ea;lia)) as (z & ((Lo & _) & _) & ->).
   pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 (proj1 RA));lia)) as Sp. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia. }
 destruct (Ea (lin3e565_seed.thirdDate h0) ltac:(unfold lin3e565_seed.thirdDate;lia)) as (Q0 & _).
 unfold lin3e767_fund.slotFee. cbv zeta. fold h0. apply (lin3e772_rich.full_paid P _ _ _ RA Rc Q0). unfold lin3e772_index.chargeAt in Ch. change (rowPrice d r u) with y. lia.
Qed.
Theorem near_two : u mod 4=2 -> (15*chargeAt P y<=352*X)%Z -> someLaw.
Proof.
 intros M Ch. pose proof plain1 as H. eexists. eexists. apply (slot_near (lin3e729_slots.slotRuns P (lin3xz1_spent.fields d r u)) F1 FV toll1).
 - intros A T z c Fl Wk St Rt. exact (lin3xz1_spent.spent_visit1 d r u (S i) H M A T z c money (row_train Ch) (room1 M Ch) Fl Wk St Rt).
 - intros mg R0 R1. exact (lin3xz1_spent.spent_E d r u (S i) H M mg R0 R1).
 - intros mg R0 R1. exact (lin3xz1_spent.spent_F1 d r u (S i) H M mg R0 R1).
 - exact (lin3xz1_plain.tags_half d r u (S i) H).
Qed.
Theorem near_strip : u mod 2=0 -> (352*X<15*chargeAt P y)%Z ->
 (u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P (if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) y)<=3999*X)%Z) -> someLaw.
Proof.
 intros Ev Lo Rm. set (n0:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) in *. pose proof U13 as U49. pose proof sizes1 as (Big & Ap & _ & Sp & _).
 assert (On:lin3xu2_core.onStrip P n0 y).
 { assert (E1:(lin3e774_residue.scale P=4*lin3e774_residue.scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold n0,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (lin3e774_residue.scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*lin3e774_residue.scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 destruct scales as (H2 & H3).
 assert (Pn:n0<=P/2 /\ P/2<=P) by (assert (1<=P/2) by (apply Nat.div_le_lower_bound;lia);assert (P/2<=P) by (apply Nat.Div0.div_le_upper_bound;lia);unfold n0;destruct (Z.leb _ _);lia).
 assert (H:lin3xz1_strip.lowEdge d r u (S i) n0).
 { unfold lin3xz1_strip.lowEdge. cbv zeta. change (rowPrice d r u) with y. unfold lin3e772_index.chargeAt in Lo.
   split;[exact Rg|]. split;[exact Plain|]. split;[exact kap1|]. split;[exact ready|]. split;[lia|]. split;[lia|]. split;[exact money|]. split;[lia|]. split;[lia|]. split;[|exact (conj early1 clear_up)].
   split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On Rm)|]. split;[exact H2|]. split;[unfold n0;destruct (Z.leb _ _);lia|]. split;[lia|]. exact wind. }
 eexists. eexists. apply (slot_near (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n0) d y (lin3e729_caller.returnFields d r u)) (lin3xw4_link.deepFront u) (lin3xw4_link.deepFront u) toll1).
 - intros A T z c Fl Wk St Rt. exact (lin3xz1_strip.low_visit d r u (S i) n0 H A T z c Fl Wk St Rt).
 - intros mg R0 R1. exact (proj1 (lin3xz1_strip.low_read d r u (S i) n0 H mg R0 R1)).
 - intros mg R0 R1. exact (proj2 (lin3xz1_strip.low_read d r u (S i) n0 H mg R0 R1)).
 - exact (lin3xz1_strip.low_tags d r u (S i) n0 H).
Qed.
Theorem near_low : someLaw \/ lowZero.
Proof.
 pose proof (Nat.div_mod_eq u 4) as D4. pose proof (Nat.div_mod_eq u 2) as D2. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as M4. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2.
 destruct (Nat.eq_dec (u mod 2) 1) as [Od|Od];[left;exact (near_odd Od)|]. assert (Ev:u mod 2=0) by lia.
 assert (Cs:u mod 4=2 \/ u mod 4=0) by lia.
 destruct (Z_le_gt_dec (15*chargeAt P y) (352*X)) as [B|B].
 - destruct Cs as [M|M];[left;exact (near_two M B)|]. right. split;[exact Cap|]. split;[exact M|]. left. exact B.
 - destruct Cs as [M|M];[left;exact (near_strip Ev ltac:(lia) (or_introl M))|].
   destruct (Z.leb (15*chargeAt P y) (472*X)) eqn:E.
   + apply Z.leb_le in E. destruct (Z_lt_ge_dec (3999*X) (150*chargeAt P y)) as [C|C];[right;split;[exact Cap|];split;[exact M|];right;exact (conj C E)|].
     left. apply (near_strip Ev ltac:(lia)). right. rewrite (proj2 (Z.leb_le _ _) E). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. lia.
   + left. apply (near_strip Ev ltac:(lia)). right. rewrite E. pose proof sizes1 as (Big & Ap & _ & Sp & _). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. unfold lin3e772_index.chargeAt,lin3e774_residue.scale.
     rewrite (Nat2Z.inj_succ P),Z.pow_succ_r by lia. replace (2*(4*X)+0)%Z with ((2*X)*4)%Z by ring. rewrite Z.div_mul by lia. lia.
Qed.
(* ---- THE CELL: date 0 mod 4, 399.9 X < 15 A <= 472 X; the date of the fee is u - 2 *)
Theorem near_cell : u mod 4=0 -> (3999*X<150*chargeAt P y)%Z -> (15*chargeAt P y<=472*X)%Z -> (Z.of_nat ka+Z.of_nat i+6<=2^Z.of_nat (S i)*Z.of_nat (S (u-3)-S (u-3)/2))%Z -> someLaw.
Proof.
 intros M4 Lo Hi Fee. pose proof U13 as U0. destruct scales as (H2 & H3).
 assert (E:lin3yb7_w_xz6_cell.edgeCell d r u (S i)).
 { unfold lin3yb7_w_xz6_cell.edgeCell. cbv zeta. unfold lin3e772_index.chargeAt in Lo,Hi. split;[exact Rg|]. split;[exact Plain|]. split;[exact kap1|]. split;[exact ready|]. split;[clear - U0;lia|]. split;[exact M4|]. split;[exact money|].
   split;[exact Lo|]. split;[exact Hi|]. split;[exact H2|]. split;[clear - H3;lia|]. split;[exact wind|]. exact (conj early1 clear_up). }
 assert (Ap:lin3yb7_w_xz6_cell.apart d r u).
 { pose proof (lin3yb7_w_xz6_cell.band _ _ _ _ E) as (B1 & B2). refine (lin3yb7_w_xz6_cell.cell_apart ka i d r u (S i) K7 ltac:(clear - I;lia) El Ek Ep (lin3yb7_w_xz6_cell.cell_one _ _ _ _ E) _ B1 B2).
   replace (thirdDate (lin3e565_tail.thirdLength u)) with (u-3) by (pose proof (lin3xi2_spent.date40 _ M4 ltac:(clear - U0;lia)) as Q0;clear - Q0;lia). exact Fee. }
 eexists. eexists. apply (slot_near (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)) FV FV toll1).
 - intros A T z c Fl Wk St Rt. exact (lin3yb7_w_xz6_cell.cell_visit1 d r u (S i) E A T z c Fl Wk St Rt).
 - intros mg R0 R1. exact (lin3yb7_w_xz6_cell.cell_E d r u (S i) E Ap mg R0 R1).
 - intros mg R0 R1. exact (lin3yb7_w_xz6_cell.cell_front1 d r u (S i) E Ap mg R0 R1).
 - exact (lin3xz1_plain.tags_half d r u (S i) (lin3yb7_w_xz6_cell.plain_cell d r u (S i) E)).
Qed.
(* ---- THE CARRYING ROW: date 0 mod 4, 15 A <= 352 X; one visit of the row above *)
Section Carry.
Hypothesis M4 : u mod 4=0.
Hypothesis Ch : (15*chargeAt P y<=352*X)%Z.
Local Notation g := (lin3e570_slots.feeAt d r (thirdDate h)).
Local Notation x := (thirdDate h+3).
Local Notation bT := (rowPrice d r (S (thirdDate h))).
Local Notation cT := (rowPrice d r (S (S (thirdDate h)))).
Local Notation NN := (2*S (dP d)+2).
Lemma q3 : q=3. Proof. pose proof M4 as M. pose proof Q as Q0. unfold thirdDate in M. clear - M Q0. pose proof (Nat.div_mod_eq (9+4*h+q) 4). lia. Qed.
Lemma h_is : lin3e565_tail.thirdLength u=h.
Proof. pose proof q3 as E. unfold lin3e565_tail.thirdLength,thirdDate. rewrite E. clear. symmetry. apply (Nat.div_unique _ _ _ 3);lia. Qed.
Lemma plainE : lin3xz1_plain.plainDate d r u (S i).
Proof.
 pose proof U13 as U0. unfold lin3xz1_plain.plainDate. cbv zeta. split;[exact Rg|]. split;[exact Plain|]. split;[exact ready|]. split;[clear - U0;lia|]. split;[exact Cap|]. split;[exact toll1|]. exact (conj early1 clear_up).
Qed.
Lemma fund a : a<u -> rowFund d r a.
Proof. intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|]. apply Nat.Div0.div_le_mono. clear - Ha. lia. Qed.
Lemma ready_room : (forall j,j<=h -> lin3e566_stream.rowReady d r j) /\ (0<=lin3e230_cost.thirdGap P (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)))%Z.
Proof.
 pose proof q3 as E. pose proof (lin3e768_prior.date_three h:thirdDate h=lin3e566_core.localDate (S h)) as Tl0. pose proof positive1 as P0. rewrite E in P0.
 assert (Gp:forall j,j<=h -> lin3e583_block.routePaid d r j).
 { intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);[clear - Hj;lia|]. pose proof E as E'. rewrite E'. replace (8+4*h+3) with (1+(5+2*h)*2) by (clear;lia). rewrite Nat.div_add by discriminate. clear - Hj. change (1/2) with 0. lia. }
 destruct (lin3yb7_w_yb1_bare.extend_route d r h Rg (Gp h (le_n _)) ltac:(intros j Hj;apply fund;rewrite E,Tl0;clear - Hj;lia) ltac:(rewrite <-Tl0;exact P0)) as (A & B).
 rewrite <-Tl0 in B. split;[|exact B]. intros j Hj. destruct (Nat.eq_dec j h) as [->|N];[exact A|]. exact (lin3e583_block.route_ready d r j Rg (Gp j Hj) (Gp (S j) ltac:(clear - Hj N;lia))).
Qed.
Lemma lam2 : (2<=dlam d)%Z. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma mass_u v a : a<=v -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) v a) (valueAt d r v a).
Proof.
 intro A. pose proof (lin3i43_cut.mass_at d r v a (proj1 R) A) as V. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 R))))) 0 (Nat.le_0_l _)) as B. change (Z.of_nat 0) with 0%Z in B. rewrite Z.pow_0_r in B.
 unfold lin3h32_line.massG in *. rewrite Z.mul_1_l in B. rewrite B in V. exact V.
Qed.
Lemma slot_ready : lin3e769_ready.slotReady P y g.
Proof.
 pose proof q3 as E. pose proof sizes1 as (Big & _ & _ & Sp & _). pose proof Ch as C. unfold lin3e772_index.chargeAt in C. pose proof positive1 as P0.
 pose proof (early1 (S (thirdDate h)) ltac:(rewrite E;clear;lia)) as (B0 & B1 & _). pose proof (early1 (S (S (thirdDate h))) ltac:(rewrite E;clear;lia)) as (C0 & C1 & _).
 assert (Ord:(bT<=y)%Z).
 { change (valueAt d r (S (thirdDate h)) (S (thirdDate h)/2)<=valueAt d r u (u/2))%Z. apply (lin3e573_order.mark_order d r _ _ u (u/2) (proj1 Viab) (proj1 (proj2 (proj2 Viab))));
   [apply Nat.Div0.div_le_upper_bound;clear;lia|apply Nat.Div0.div_le_upper_bound;clear;lia|rewrite E;clear;lia|apply Nat.Div0.div_le_mono;rewrite E;clear;lia]. }
 assert (Hb:lin3e229_hit.hitValue P y (Z.of_N g)=lin3e229_hit.hitY P bT cT y).
 { unfold lin3e570_slots.feeAt. rewrite (lin3e271_full.train_price d _ _ (proj1 R) B0 C0). exact (lin3e229_hit.hit_closed _ _ _ _ (proj1 Rg)). }
 pose proof (lin3xx6_route.hit_bandE P bT cT y (proj1 Rg) B0 B1 C0 C1 Ord C) as Hr.
 destruct Hr as (H1 & H2). unfold lin3e769_ready.slotReady. rewrite Hb.
 assert (Mb:lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) bT).
 { change bT with (valueAt d r (S (thirdDate h)) (S (thirdDate h)/2)). replace (S (thirdDate h)/2) with (5+2*h) by (unfold thirdDate;apply (Nat.div_unique _ 2 _ 0);clear;lia). replace (S (thirdDate h)) with (10+4*h) by (unfold thirdDate;clear;lia). apply mass_u. clear. lia. }
 assert (Mc:lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) cT).
 { change cT with (valueAt d r (S (S (thirdDate h))) (S (S (thirdDate h))/2)). replace (S (S (thirdDate h))/2) with (5+2*h) by (unfold thirdDate;apply (Nat.div_unique _ 2 _ 1);clear;lia). replace (S (S (thirdDate h))) with (S (10+4*h)) by (unfold thirdDate;clear;lia). apply mass_u. clear. lia. }
 assert (Y0:(0<=lin3e229_hit.hitY P bT cT y)%Z) by (clear - H1;lia).
 destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) (10+4*h) (5+2*h) bT cT y ltac:(clear;lia) Mb Mc Y0) as (a & j & t & Wn).
 apply (lin3xx7_slot.all_edge _ a j t _ Y0);[|exact Wn]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat NN) ltac:(lia) ltac:(lia)) as N0. clear - H2 N0. lia.
Qed.
Lemma pass_once : lin3yb1_carry.passOnce d r u h.
Proof.
 pose proof q3 as E. pose proof ready_room as (Rr & Rm). exists (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)). split.
 - rewrite <-(lin3i49_form.ret_cut d r h 3 (le_n _)). pose proof (lin3e768_prior.phase_three d r x) as Pt. assert (Tx:lin3e565_tail.thirdLength x=h) by (pose proof h_is as Hh;rewrite E in Hh;exact Hh). cbv zeta in Pt. rewrite Tx in Pt. exact (Pt eq_refl).
 - split;[exact (row_train Ch)|]. split;[exact toll1|]. split;[exact slot_ready|]. split;[exact Rm|]. rewrite E. exact (lin3yb7_w_yb1_bare.sent_gen d r h lam2 Rr).
Qed.
Definition carrySlot : list run->list run := lin3e20_zone.trailRuns [lin3e768_pass.backGap P y g].
(* what the extra visit of the row above (from its runs at its own deadline) is worth: a pass of this row *)
Definition carryPass : Prop := forall A R0 t c w T',visitsV P (rowIn d r) (S u) A -> overV A d r R0 h t c -> lin3e672_lean.walks (Pnx P) (lin3e570_ready.childClock d r h) [] (runsZ (Pnx P) t R0) w T' ->
 exists T post dst,c -[tm]->* dst /\ A T (S u) post dst /\ runsZ P post T=runM d r u (S u) (lin3yb1_carry.bareOf d r u h) (Some carrySlot) (runsZ (Pnx P) w T').
Theorem carry_pass : carryPass.
Proof.
 intros A R0 t c w T' V O Child. pose proof V as (F & Flat & Walk). destruct O as (z & (Pz & Ez & Et) & Start). pose proof q3 as E.
 destruct (risesK d r (thirdDate h) _ z q false 0 Q (fun v Hv=>fund v (proj2 Hv)) Pz Ez) as (w1 & Act & Pw & Tw & Vw).
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R0 u w1 c1).
 { destruct (Flat R0 (thirdDate h) z c q false 0 w1 ltac:(clear;lia) ltac:(rewrite E;clear;lia) Start Act) as (c1 & Run & Nx). exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Nx]. }
 destruct Mid as (c1 & Run1 & Start1). destruct pass_once as (gf & Efs & Band & Lt & Check & Room & Sent). rewrite <-Sent in Child.
 assert (Child2:lin3e672_lean.walks (Pnx P) (lin3e525_tick.further P y g gf) [] (runsZ (Pnx P) (List.tl w1) R0) w T') by (rewrite Tw,Et;exact Child).
 assert (Vq:visible w1=lin3i38_kept.cutFields d r h 3) by (rewrite <-E;exact Vw).
 pose proof (even4 u M4) as Ev.
 destruct (lin3yb1_carry.carry_visit d r u h w1 R0 w T' gf _ Viab Ra durable marked ltac:(pose proof U13 as U0;clear - U0;lia) Ev Band Lt Check Room Pw (eq_trans Vq Efs) Child2) as (w2 & Act2 & Kp2).
 destruct (Walk R0 u _ _ _ _ (Nat.lt_succ_diag_r u) Start1 Act2) as (c2 & Run2 & Start2). exists T',w2,c2.
 split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact Start2|]. pose proof (proj2 Kp2) as Rk. rewrite Rk. rewrite (lin3xf4_cut.half_even u Ev). unfold runM,lin3e766_roll.afterPasses. cbn [fromM slotM]. rewrite Nat.sub_diag. reflexivity.
Qed.
Theorem carry_links : let v:=lin3yb1_carry.bareOf d r u h in raiseM d r u (S u) v (Some carrySlot) /\ linkM false d r u (S u) (S u) v (Some carrySlot) (nearNx FE F1 false) /\
 (((valueAt d r (S u) 0<=AP P)%Z \/ spentMark d r (S u)) -> linkM true d r u (S u) (S (S u)) v (Some carrySlot) (nearNx FE F1 true)).
Proof.
 cbv zeta. pose proof plainE as Pn. assert (Es:carrySlot=lin3e20_zone.trailRuns [lin3e768_pass.backGap P y (lin3e570_slots.feeAt d r (thirdDate (lin3e565_tail.thirdLength u)))]) by (rewrite h_is;reflexivity).
 refine (slot_links _ FE F1 toll1 _ _ (lin3xz1_plain.tags_half d r u (S i) Pn) _);rewrite Es;intros mg R0 R1.
 - exact (lin3xz6_carry.carry_E d r u (S i) Pn M4 Ch mg R0 R1).
 - exact (lin3xz6_carry.carry_F1 d r u (S i) Pn M4 Ch mg R0 R1).
Qed.
Lemma carry_exit b fr : nearNx FE F1 b fr<>FV. Proof. destruct b,fr;discriminate. Qed.
End Carry.
(* ALL TOGETHER, PRICE AT MOST AP: cy flags the carrying rows *)
Theorem low_kind cy : (cy=true <-> u mod 4=0 /\ (15*chargeAt P y<=352*X)%Z) -> (u mod 4=0 -> (Z.of_nat ka+Z.of_nat i+6<=2^Z.of_nat (S i)*Z.of_nat (S (u-3)-S (u-3)/2))%Z) ->
 exists v S0 nx,nearRowGives cy d r h u v S0 nx.
Proof.
 intros F Fee. destruct cy.
 - destruct (proj1 F eq_refl) as (M4 & Ch). destruct (carry_links M4 Ch) as (A & B & C). exists (lin3yb1_carry.bareOf d r u h),carrySlot,(nearNx FE F1).
   split;[discriminate|]. split;[intros _;exact (carry_pass M4 Ch)|]. split;[exact A|]. split;[exact B|]. split;[exact C|]. intros _ b fr. exact (carry_exit b fr).
 - apply law_row;[reflexivity|]. destruct near_low as [L|(_ & M4 & [Ch|(Lo & Hi)])];[exact L| |exact (near_cell M4 Lo Hi (Fee M4))].
   exfalso. pose proof (proj2 F (conj M4 Ch)) as E. discriminate.
Qed.
End One.
