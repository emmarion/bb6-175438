(* lin3yb7_w_yb1_lineR (stage lin3yb1), header by work/lin3yb1/gen_line9.py, text by hand: THE LINE LEVEL FROM ANY ROW LAWS, NO ROOT LEFT.  k = level N = 1 mod 4, k >= 9, m = rootM k.
   rowsOff N   : what the rows must give: the three top rows tied, row two dated before m, and laws lin3yb7_w_yb1_kindA.rowLaw / carryOK for some choice cy of carrying rows.
   Own k       : ANY list of gaps with  rowsOff N \/ Own (level N)  (hypothesis Off).
   line_levelR : then stepAt k, or a stop with Own k.   line_restsR : the same for the rung.   Every root is covered (lin3yb7_w_yb1_edgeM.root_any), one step theorem (lin3yb1_stepM.step_ofE) for all.
   gapList RG  : some row in RG, or GAP_two_gone9, GAP_two_tie, ROWGAP_date; gapListN RG : the same without ROWGAP_date.   offGN, offG : rowsOff off gapListN RG, off gapList RG, for ANY row gap RG with a law off it (LawG) that contains rowRest and the carry gaps.
   TO CLOSE A ROW GAP: exchange RG and its law.   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb7_date lin3xy9_top.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
From L3 Require lin3yb1_line lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb1_step2 lin3yb1_low lin3yb1_grow2 lin3yb1_date lin3xf3_ofree lin3ya3_rows lin3ya7_third.
From L3 Require Import lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Local Notation ownGap := lin3yb1_line.ownGap.
Local Notation rowsGapL := lin3yb1_line.rowsGapL.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootPays := lin3yb1_root.rootPays.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation row_tall := lin3yb1_kind2.row_tall.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
From L3 Require lin3yb7_w_yb1_ckind lin3yb1_grow3 lin3yb1_line2 lin3xx2_rest lin3xx2_cover lin3ya9_lcover lin3ya1_cond.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation low3 := lin3yb1_line2.low3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
From L3 Require lin3yb7_w_yb1_line3 lin3yb7_w_xy1_ckind.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation GAP_carry_top := lin3yb7_w_yb1_line3.GAP_carry_top.
Local Notation GAP_carry_mid := lin3yb7_w_yb1_line3.GAP_carry_mid.
Local Notation GAP_carry_tied := lin3yb7_w_yb1_line3.GAP_carry_tied.
Local Notation GAP_carry_tall := lin3yb7_w_yb1_line3.GAP_carry_tall.
From L3 Require lin3yb7_w_xy1_kind2 lin3e772_index lin3e259_index lin3yb1_edge1 lin3yb1_edge2 lin3yb7_w_xy1_line4 lin3e20_zone lin3e570_row lin3e41_fin lin3h22_values lin3xy2_step lin3xy2_low lin3yb7_w_xy2_kind lin3xw4_row lin3xv9_deep lin3xu2_core.
Local Notation ownGap4 := lin3yb7_w_xy1_line4.ownGap4.
Local Notation rowsGapL4 := lin3yb7_w_xy1_line4.rowsGapL4.
Local Notation rowsGivenM := lin3xy2_step.rowsGivenM.
Import ListNotations.
From L3 Require lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_ckind6 lin3yb1_stepM lin3yb7_w_yb1_edgeM lin3yb7_w_yb1_edge5 lin3yb7_w_yb1_grow5 lin3yb1_mlaw lin3yb7_w_xy5_cover.
Local Notation edge3 := lin3yb7_w_yb1_edge5.edge3.
Local Notation upn n := (upperP (level n)).
Local Notation rootC := lin3yb1_own.rootC.
Definition rowsOff (N:nat) : Prop := let k:=level N in let m:=rootM k in
 (lin3yb1_date.topDatesL k m /\ lin3yb1_date.lU k m 0<m) /\ exists cy:nat->bool,
 (forall i,i+5<=k -> lin3yb1_date.lU k m i<lin3yb1_date.lM k m i -> lin3yb7_w_yb1_kindA.rowLaw N m (lin3yb7_w_yb1_kindA.belowA cy i) (cy i) i) /\
 (forall i,i+5<=k -> cy i=true -> lin3yb7_w_yb1_kindA.carryOK N m i) /\ (edge3 k -> lin3yb7_w_yb1_kindA.rowLaw N m true (cy 0) 0).
Definition endsAt (k:nat) : Prop := LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4).
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Ro : rowsOff N.
Theorem rowsR QE : Q<=QE<=6+Q -> rowsGivenM N (rootM k) (rootS k) QE (fun B B1=>B1=B) (fun _=>True).
Proof.
 intro Hq. destruct Ro as ((Tp & NT) & cy & Lw & Cy & _). destruct (lin3yb7_date.cut_index_free k (rootM k) K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 exact (lin3yb7_w_yb1_kindA.rows_ofL N (rootM k) c cy (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) (fun q H=>lin3yb1_own.own_limit N _ Kz K9 K41 q ltac:(lia)) Tp NT CM Ti Lw Cy
  (rootS k) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS k) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia))).
Qed.
Theorem bumpedR QE : Q<=QE<=6+Q -> edge3 k -> rowsGivenM N (rootM k) (rootS k) QE (lin3xy2_low.visitedMap (lin3e20_zone.Pnx (upperP k)) (lin3e570_row.rowIn (lin3e41_fin.d3K k 0 0 0) (@lin3h22_values.amountAt true k 0) (S (rootM k)))) (fun f=>f=lin3f27_link.FE).
Proof.
 intros Hq E3. destruct Ro as ((Tp & NT) & cy & Lw & Cy & L0). specialize (L0 E3). destruct E3 as (T3 & _ & L3). destruct (lin3yb7_date.cut_index_free k (rootM k) K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 assert (X15:(rootX k<=15*X k)%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));unfold lin3e772_index.chargeAt in L3;lia).
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 exact (lin3yb7_w_yb1_kindA.bumped_ofL N (rootM k) c cy (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM Ti Lw Cy
  (rootS k) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS k) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) L0
  (lin3yb7_w_xy1_kind2.four_two N (rootM k) c (conj K9 (le_n _)) Lim Tp NT CM ltac:(lia) X15)).
Qed.
(* ANY EXIT, ANY ROOT *)
Theorem behindR z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE))) ->
 stepFrom N.
Proof.
 intros EN Z1 Kz Hq Zq Ex Nf Win. assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_band N _ Kz K9) as (_ & _ & _ & B4 & B5 & _). pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (Q2:S QE<=2*upn N). { assert (Pu:upn N=8*P0K k+16) by (unfold upperP,lin3e20_zone.Pnx,PK;clear;lia). rewrite Pu. revert B4 B5 Hq. generalize (4^(5+S z)) (P0K k) (lastTurnL k). clear. intros. lia. }
 assert (Lt:rootS k<=QE) by lia. assert (Bs:2*(8*k+64)<=rootS k) by lia.
 destruct (lin3yb7_w_yb1_edgeM.root_any N _ Kz K9 K41 QE Lt Zq) as [(ex & h & Br & f & Se & RL)|E3].
 - refine (lin3yb1_stepM.step_ofE ex N z (rootM k) (rootS k) QE (5+QE) h Br f fr qe _ _ EN Z1 K9 K41 Lf Bs Lt Zq _ I Ex Nf (rowsR (5+QE) ltac:(lia)) _).
   + intros B B1 E. rewrite E. exact (RL B).
   + exact (lin3yb1_stepM.win_late N z (rootS k) h QE qe ex EN (proj1 (RL (fun X=>X))) Lt Q2 Se Win).
 - pose proof (bumpedR (5+QE) ltac:(lia) E3) as R. destruct E3 as (T3 & Np & L3).
   assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;lia).
   assert (Cv:lin3x03_mid.cutDate (rootM k) 3=rootC k) by (unfold lin3x03_mid.cutDate;lia).
   assert (Rt:lin3yb7_w_yb1_edge5.edgeR N (rootM k)) by exact (lin3yb7_w_yb1_edge5.edge_part N (rootM k) K7 ltac:(lia) ltac:(lia) L3).
   assert (RL:forall M M1,lin3xy2_low.visitedMap (lin3e20_zone.Pnx (upperP k)) (lin3e570_row.rowIn (lin3e41_fin.d3K k 0 0 0) (@lin3h22_values.amountAt true k 0) (S (rootM k))) M M1 ->
     lin3yb1_stepM.rootLawE (lin3yb1_mlaw.slack N) N (rootM k) (rootS k) (2*rootM k+8) (fun X=>lin3e20_zone.trailRuns [lin3yb1_edge2.edgeGap N (rootM k)] X) (lin3f27_link.FE,3) M M1).
   { intros M M1 V. rewrite Es. exact (lin3yb7_w_yb1_edgeM.edge_lawM N (rootM k) M M1 K7 (lin3yb1_own.own_depth N _ Kz K9) Rt (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) V). }
   assert (Rd:lin3ya7_exit.readyAt N (rootS k) (2*rootM k+8)).
   { pose proof (lin3yb1_edge1.edge_root_ready N (rootM k) K7 (proj1 Rt)) as Rd. rewrite <-Es in Rd. unfold lin3ya7_exit.readyAt.
     assert (Mk1:lin3e259_index.markerAt 2 (rootS k)=2*rootM k+8) by (rewrite Es;unfold lin3x03_mid.cutDate,lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);clear;lia). rewrite <-Mk1. exact Rd. }
   assert (Se:lin3yb1_mlaw.slack N<=3*upn N+10) by (unfold lin3yb1_mlaw.slack;clear;lia).
   exact (lin3yb1_stepM.step_ofE (lin3yb1_mlaw.slack N) N z (rootM k) (rootS k) QE (5+QE) _ _ _ fr qe _ _ EN Z1 K9 K41 Lf Bs Lt Zq RL eq_refl Ex Nf R (lin3yb1_stepM.win_late N z (rootS k) _ QE qe _ EN Rd Lt Q2 Se Win)).
Qed.
Theorem four_endsR : LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> stepFrom N.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. assert (Lt:rootS k<Q) by lia.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (behindR z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) _). intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - refine (behindR z (S Q) _ _ EN Z1 Kz ltac:(lia) V (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) _). intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - refine (behindR z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
 - destruct (lin3xx2_rest.lean_exit N K9 LS) as (Ex & _). refine (behindR z Q _ _ EN Z1 Kz ltac:(lia) Zq Ex ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Section Join.
Variable Own : nat->Prop.
Hypothesis Off : forall N,9<=level N -> level N mod 4=1 -> rowsOff N \/ Own (level N).
Lemma ends_atR k : 9<=k -> k mod 4=1 -> endsAt k -> stepFrom (k-4) \/ (endsAt k /\ Own k).
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E.
 destruct (Off (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41)) as [R|G];[left|right;rewrite E in G;exact (conj H G)].
 exact (four_endsR (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) R H).
Qed.
Theorem line_restsR k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>endsAt j /\ Own j) k.
Proof. intros K9 K41. pose proof (ends_atR k K9 K41) as F. unfold endsAt in F at 1. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
Theorem line_levelR k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ (endsAt k /\ Own k).
Proof.
 intros K9 K41. apply (lin3yb7_w_xy5_cover.stop_off _ k K9 K41 (line_restsR k K9 K41)).
 pose proof (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_restsR k K9 K41)) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lineGap3.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ (endsAt k /\ Own k)).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3xx2_cover.lean_kind;rewrite E;assumption).
   destruct (ends_atR k K9 K41 ltac:(unfold endsAt;tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
End Join.
(* ROW GAPS AS AN ARGUMENT *)
Definition GAP_two_gone9 (k m:nat) : Prop := edge3 k /\ lin3yb7_w_xy2_kind.twoGone k m.
Definition gapList (RG:nat->nat->nat->Prop) (k:nat) : Prop := let m:=rootM k in (exists i,i+5<=k /\ RG k m i) \/ GAP_two_gone9 k m \/ GAP_two_tie k m \/ ROWGAP_date k m.
(* the same without the date gap: k >= 9, m = rootM k has the top dates (lin3xy9_top.top_line) and no row is cut at a low date any more (lin3yb7_date.cut_free) *)
Definition gapListN (RG:nat->nat->nat->Prop) (k:nat) : Prop := let m:=rootM k in (exists i,i+5<=k /\ RG k m i) \/ GAP_two_gone9 k m \/ GAP_two_tie k m.
Theorem listN_in RG k : gapListN RG k -> gapList RG k.
Proof. unfold gapListN,gapList. cbv zeta. tauto. Qed.
Section Gaps.
Variable RG : nat->nat->nat->Prop.
Hypothesis LawG : forall n m b i,~RG (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lin3yb1_date.lU (level n) m i<lin3yb1_date.lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (lin3yb7_w_xy2_kind.carryL (level n) m i) i.
Hypothesis RestG : forall k m i,lin3yb7_w_xy2_kind.rowRest k m i -> RG k m i.
Hypothesis CarryG : forall k m i,lin3yb7_w_yb1_ckind6.carryGap k m i -> RG k m i.
Variable N : nat.
Local Notation k := (level N).
Theorem offGN : 9<=k -> k mod 4=1 -> ~gapListN RG k -> rowsOff N.
Proof.
 intros K9 K41 NG. unfold rowsOff. cbv zeta. unfold gapListN in NG. cbv zeta in NG. set (m:=rootM k) in *.
 assert (Tp:lin3yb1_date.topDatesL k m) by exact (lin3xy9_top.top_line k K9).
 assert (NT:lin3yb1_date.lU k m 0<m) by (destruct (lt_dec (lin3yb1_date.lU k m 0) m) as [H|H];[exact H|exfalso;apply NG;do 2 right;unfold GAP_two_tie;lia]).
 assert (Ro:forall i,i+5<=k -> ~RG k m i) by (intros i I G;apply NG;left;exists i;exact (conj I G)).
 split;[exact (conj Tp NT)|]. destruct (lin3yb7_date.cut_index_free k m K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold m in Ec.
 assert (Lim:forall q,q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 exists (lin3yb7_w_xy2_kind.carryL k m). split.
 { intros i I Lt. apply LawG;[exact (Ro i I)| |exact Lt]. destruct i as [|j];[discriminate|]. cbn [lin3yb7_w_yb1_kindA.belowA]. intros C (Ms & Ev & Lo & Sp).
   apply (Ro (S j) I). apply RestG. split;[exact Ms|]. do 2 right. split;[exact Ev|]. split;[exact Lo|right]. split;[|exact Sp].
   exists j. split;[reflexivity|]. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C _]. exact C. }
 split.
 { intros i I C. refine (lin3yb7_w_yb1_kind9.carry9 N m c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM i I _ C). intro G. exact (Ro i I (CarryG _ _ _ G)). }
 intro E3. apply LawG;[exact (Ro 0 ltac:(lia))|intros _ G;apply NG;right;left;exact (conj E3 G)|]. change (lin3yb1_date.lM k m 0) with (S m). lia.
Qed.
Theorem offG : 9<=k -> k mod 4=1 -> ~gapList RG k -> rowsOff N.
Proof. intros K9 K41 NG. apply (offGN K9 K41). intro G. exact (NG (listN_in RG k G)). Qed.
End Gaps.
