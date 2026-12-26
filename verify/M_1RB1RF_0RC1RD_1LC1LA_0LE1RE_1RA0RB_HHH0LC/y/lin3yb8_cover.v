(* lin3yb8_cover, by hand (stage lin3yb8): THE CHILD COVER WITHOUT KID_wide_up, over lin3ya4_cover11.child_step12.
   wide_isL  : a row lin3xy4_gate.wideRow is unpaid at a date 0 mod 4 and does not lean (carriesL).   wide_row : lin3ya4_cover10.wide_carry is wideRow, any row.
   clean_W   : every row from three up has a state lin3yb8_row.GoodW and the row above a carry is Paid (lin3yb8_up.CleanW), or a gap of the list.
   carry_two : row two carrying (any price with 15 A <= 352 tops), row three paid, every root: the step (lin3ya4_cover11.step_wideA, lin3ya4_cover10.step_wide with CleanW).   calm_two : row two in any other state.
   KIDGAPW   = lin3ya4_cover11.KIDGAP12 without KID_wide_up: GAP_missF, GAP_short, GAP_next, KID_carry_next.
   child_stepW : NOTHING ASSUMED.   gapW_12 : KIDGAPW implies KIDGAP12.   gapW_false96, gapW_false288.
   No level cap, no number test as a premise.  It does not say that a level in a gap fails, nor that the machine never halts. *)
From L3 Require lin3yb8_row lin3yb8_up lin3ya4_cover11 lin3ya4_again1 lin3ya4_car2 lin3ya6_rows.
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya4_cover8 lin3ya4_cover10 lin3ya4_seed0 lin3ya4_seed1 lin3xy7_cover lin3ya1_gaps lin3e696_last lin3i08_join lin3xw1_cover lin3f27_fold lin3ya4_prop lin3e668_law lin3xx7_cover lin3ya4_up0 lin3ya4_wide0 lin3ya4_wide1 lin3xy4_gate lin3xy6_cover lin3xy6_rows lin3xy6_prod lin3xy6_head lin3ya4_prod lin3ya1_cond lin3ex1_levels lin3ya0_width lin3ya0_free lin3xy1_near lin3e772_index lin3xx7_grow lin3f27_link lin3e223_place.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xx7_state lin3xw1_cover lin3ya4_cover6.
Import ListNotations.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation lowRoot8 := lin3ya4_cover8.lowRoot8.
Local Notation rowsX := lin3xx7_grow.rowsX.
Local Opaque lin3e671_law.rootDate.
Local Notation KIDROWS10 := lin3ya4_cover10.KIDROWS10.
Local Notation wide_carry := lin3ya4_cover10.wide_carry.
Local Notation GoodW := lin3yb8_row.GoodW.
Local Notation wideRow := lin3xy4_gate.wideRow.
Definition KIDROWSW (k:nat) : Prop := lin3xy7_cover.GAP_missF k \/ lin3xy7_cover.GAP_short k \/ lin3xy6_cover.GAP_next k.
Definition KIDGAPW (k:nat) : Prop := KIDROWSW k \/ KID_carry_next k.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (lin3e223_place.upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Let Z1 : 1<=z := Nat.le_trans _ _ _ (Nat.le_succ_diag_r 1) Z2.
Hypothesis K4 : k mod 4=0.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
Local Notation Rows := (GAP_missL k \/ GAP_edge k \/ lin3xy6_cover.GAP_next k).
Lemma wide_isL j : wideRow k j -> carriesL k j.
Proof.
 intros ((Ev & Jm & _ & _ & Tl & _) & M4 & Ch). split;[split;[clear -Jm;lia|exact (conj Tl M4)]|]. intros (_ & _ & _ & E). specialize (E Ev). unfold lin3e772_index.chargeAt in Ch. unfold price,top in E.
 assert (X0:(0<4^Z.of_nat (dP (rD k j)))%Z) by (apply Z.pow_pos_nonneg;lia). clear -Ch E X0. lia.
Qed.
Lemma wide_row j : j+5<=k -> lin3ya4_cover10.wide_carry k j -> wideRow k j.
Proof.
 intros J ((Jm & M4 & Cap & _) & Ch). pose proof (lin3xy6_cover.low_not n0 z Kz Z2 K4) as Low.
 assert (Ev:rU k j mod 2=0) by (clear -M4;pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
 pose proof (zero_low k j K ltac:(clear -J;lia) (lin3xv6_cover.c24 n0 z Kz) (fun i Q=>Low i ltac:(clear -Q J;lia))) as Z0. pose proof (Low j J) as U.
 split;[|exact (conj M4 Ch)].
 exact (lin3xy6_rows.even_row k j K ltac:(clear -J;lia) U Jm (saved_pos k j (rM k j-1) K ltac:(clear -J;lia) ltac:(clear -U Jm;lia) Z0) Ev Cap).
Qed.
Lemma state_W j : j+5<=k -> (exists st,GoodW k j st) \/ Rows.
Proof.
 intro J. destruct (lin3ya4_cover10.state_ten n0 z Kz Z2 K4 j J) as [(st & G & _)|[W|H]];[left;exists st;left;exact G|left;exists (Old (Reg Carry));right;exact (conj (wide_row j J W) eq_refl)|tauto].
Qed.
Lemma paid_W j st : j+4<=k -> GoodW k j st -> paid k j -> st=Old (Reg Paid).
Proof. intros J [G|(W & _)] P;[exact (lin3xy6_cover.paid_is n0 z Kz j st J G P)|]. destruct (wide_isL j W) as ((_ & Q & _) & _). destruct P as (_ & P). exfalso. exact (proj1 (Z.lt_nge _ _) Q P). Qed.
Lemma states_W len : len<=2+z -> (exists sts,forall i,1<=i<1+len -> GoodW k i (sts i)) \/ Rows.
Proof.
 induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 destruct (state_W (1+len) ltac:(lia)) as [(st & H)|H];[|right;exact H].
 left. exists (fun i=>if Nat.eqb i (1+len) then st else sts i). intros i I. destruct (Nat.eqb_spec i (1+len)) as [->|Ne];[exact H|exact (G i ltac:(lia))].
Qed.
Theorem clean_W : (exists sts,lin3yb8_up.CleanW n0 z sts) \/ Rows.
Proof.
 pose proof (lin3xw9_top.top_dates k ltac:(clear -Kz Z2;lia)) as D. destruct (states_W (2+z) (le_n _)) as [(sts & G)|G];[|tauto].
 assert (Cy:forall i,1<=i<3+z -> xCarry (sts i)=true -> carriesL k i) by (intros i I E;exact (wide_isL i (lin3yb8_row.carry_wide k i _ (G i ltac:(lia)) E))).
 assert (Nx:forall len,len<=2+z -> (forall j,1<=j<1+len -> xCarry (sts j)=true -> sts (S j)=Old (Reg Paid)) \/ Rows).
 { induction len as [|len IH];intro Ln;[left;intros j J;lia|]. destruct (IH ltac:(lia)) as [A|A];[|right;exact A].
   destruct (xCarry (sts (1+len))) eqn:Ec.
   - pose proof (Cy (1+len) ltac:(lia) Ec) as Cj. pose proof (lin3xy6_cover.carry_top n0 z Kz Z2 K4 (1+len) D Cj ltac:(lia)) as Lo.
     destruct (kind_dec (kindOf k (S (1+len))) Paid) as [Q|Q].
     + left. intros j J H. destruct (Nat.eq_dec j (1+len)) as [->|Ne];[exact (paid_W (S (1+len)) _ ltac:(lia) (G (S (1+len)) ltac:(lia)) (proj1 (kind_paid _ _) Q))|exact (A j ltac:(lia) H)].
     + right. do 2 right. exists (1+len). split;[lia|]. split;[lia|]. split;[exact Cj|intro R;exact (Q (proj2 (kind_paid _ _) R))].
   - left. intros j J H. destruct (Nat.eq_dec j (1+len)) as [->|Ne];[rewrite Ec in H;discriminate H|exact (A j ltac:(lia) H)]. }
 destruct (Nx (2+z) (le_n _)) as [A|A];[|tauto]. left. exists sts. split;[intros i I;exact (G i ltac:(lia))|]. split;[|split;[intros j J;exact (A j ltac:(lia))|exact D]].
 intros i E I. destruct i as [|i];[exact Z1|]. exact (lin3xy6_cover.carry_top n0 z Kz Z2 K4 (S i) D (Cy (S i) ltac:(lia) E) I).
Qed.
(* THE ROOTS: any marker, or the root that walks row two once more *)
Theorem roots : (exists u m B f lo,lin3ya4_seed0.RootAt n0 u m B f lo) \/ (C mod 4=3 /\ (15*(12*Z.of_nat P+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat P)%Z).
Proof.
 destruct (lin3ya4_cover8.root_kinds8 n0 z Kz Z2 K4) as [(u & B & f & lo & Ra)|[H|T]];[left;do 5 eexists;exact (lin3ya4_seed0.at_any n0 u B f lo Ra)|right;exact H|left;exact (lin3ya4_cover11.low_root n0 z Kz Z2 T)].
Qed.
Theorem carry_two sts : lin3yb8_up.CleanW n0 z sts -> wideRow k 0 -> paid k 1 -> lin3xy6_prod.Step n0 z.
Proof.
 intros Cl Wd Pd. pose proof Cl as (G & _). pose proof (paid_W 1 _ ltac:(clear -Kz;lia) (G 1 ltac:(lia)) Pd) as E1.
 pose proof (lin3yb8_row.good_calm k 1 _ (G 1 ltac:(lia)) ltac:(rewrite E1;reflexivity)) as G1.
 pose proof (lin3xx7_cover.factX k 1 _ (proj1 G1)) as F1. assert (Lt3:rU k 1<rM k 1) by (rewrite E1 in F1;exact (proj1 F1)).
 pose proof (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)) as Far. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 assert (Rs:lin3xy6_rows.Raised k 1 true lin3f27_link.FE (sts 1)) by (intros _;exact (conj E1 (conj eq_refl (lin3ya4_wide1.raises_three n0 z Kz Wd)))).
 assert (Sp:forall b T,xrowsB k 1 b (rowsX k sts 1 (2+z)) T=xrowB k 1 b (sts 1) (xrowsB k 2 (xCarry (sts 1)) (rowsX k sts 2 (S z)) T)) by (intros b T;change (2+z) with (S (S z));rewrite lin3xx7_grow.rowsX_S;reflexivity).
 destruct (lin3ya4_cover8.rear_all n0 z Kz K4) as (hh & cb & (Sz & TD & Law & Stop)). destruct roots as [(u & m & B & f & lo & Ra)|(M & H)].
 - refine (lin3yb8_up.step_W n0 z Kz Z2 sts Cl K4 _ _ hh cb (lin3ya4_seed1.overT k u m B (rowsRuns [rowV k 0 false Carry]) TD) _ 22%Z _ true ltac:(lia) Sz (le_n _) Rs _ (lin3ya4_seed1.head_carryB n0 z Kz Z2 u m lo B f Ra TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Wd Far)).
   intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_wide0.cross_wide n0 _ _ mid K Wd F1 Lt3 Bt) as (m1 & Run1 & At). rewrite <-Sp in At.
   destruct Ra as (_ & _ & RL & _). destruct (RL _ m1 At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
   exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
 - refine (lin3yb8_up.step_W n0 z Kz Z2 sts Cl K4 lin3ya4_prop.none lin3ya4_prop.none hh cb (lin3ya4_again1.lateTail n0 (rowsRuns [rowV k 0 true Carry]) TD) _ 22%Z lin3f27_link.FE true ltac:(lia) Sz (le_n _) Rs _ _).
   + intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_wide0.cross_wide n0 _ _ mid K Wd F1 Lt3 Bt) as (m1 & Run1 & At). rewrite <-Sp in At. pose proof (proj1 Wd) as (Ev & _ & _ & _ & Tl & _).
     destruct (lin3ya4_again1.root_again n0 z Kz M H _ _ m1 (lin3ya6_rows.row_again k (lin3xu0_walk.bareSlot k 0) _ K Ev Tl) At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
     exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
   + assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
     assert (R1:rM k 1<=finalK k/2).
     { change (rM k 1) with (lin3e565_tail.thirdLength (rU k 0)). unfold lin3e565_tail.thirdLength. change (rM k 0) with (S (finalK k)) in Far. pose proof (Nat.Div0.mul_div_le (rU k 0-9) 4). apply Nat.div_le_lower_bound;lia. }
     exact (lin3ya4_again1.head_again n0 z Kz Z1 M H _ _ _ (lin3ya4_car2.slack k) TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M H)) Cq (lin3ya4_wide1.read_late n0 z Kz Z1 M H Wd Far)
      ltac:(rewrite Sl;change (rM k 0) with (S (finalK k)) in *;change (rU k 0) with (lin3e653_start.horizonX k) in *;replace (S (finalK k)-lin3e653_start.horizonX k) with (S (finalK k-lin3e653_start.horizonX k)) by lia;clear -R1;unfold Pnx;lia)).
Qed.
Theorem calm_two sts st : lin3yb8_up.CleanW n0 z sts -> GoodK k 0 st -> xCarry st=false -> lin3xy6_prod.Step n0 z.
Proof.
 intros Cl G0 Ec. apply (lin3yb8_up.step_calm n0 z Kz Z2 sts Cl K4).
 assert (Lw:forall Q:Prop,lowRoot8 k -> (forall u m B f lo,lin3ya4_seed0.RootAt n0 u m B f lo -> Q) -> Q) by (intros Q T H;destruct (lin3ya4_cover11.low_root n0 z Kz Z2 T) as (u & m & B & f & lo & Ra);exact (H _ _ _ _ _ Ra)).
 destruct st as [s|Sl f0].
 - destruct G0 as ((_ & Es & GE) & _). destruct (leans_dec k 0) as [L|L].
   + destruct (lin3xy6_head.head_lean n0 z Kz Z2 K4 GE L) as [H|T];[exact H|]. apply (Lw _ T). intros u m B f lo Ra.
     exact (lin3xy6_head.from_part n0 z Kz K4 (lin3ya4_seed1.part_leanA n0 z Kz Z2 u m lo B f Ra (lin3ya4_cover8.lean_fact n0 GE L))).
   + refine (lin3xy6_head.head_plain n0 z Kz Z2 K4 (proj1 (proj2 GE) L) _). intro Kc. rewrite (kindE_reg k 0 L),Kc in Es. rewrite Es in Ec. discriminate Ec.
 - destruct (lin3xy6_head.head_law n0 z Kz Z2 K4 Sl f0 G0) as [H|T];[exact H|]. apply (Lw _ T). intros u m B f lo Ra.
   exact (lin3xy6_head.from_part n0 z Kz K4 (lin3ya4_seed1.part_lawA n0 z Kz Z2 u m lo B f Ra Sl f0 G0)).
Qed.
Theorem step_wideW : lin3xy6_prod.Step n0 z \/ KIDGAPW k.
Proof.
 assert (R:Rows -> KIDROWSW k).
 { pose proof (lin3xy7_cover.missL_split k ltac:(clear -Kz Z2;lia)). pose proof (lin3xy7_cover.edge_short k ltac:(clear -Kz Z2;lia)). unfold KIDROWSW. tauto. }
 unfold KIDGAPW. destruct clean_W as [(sts & Cl)|H];[|tauto]. destruct (state_W 0 ltac:(clear -Kz;lia)) as [(st & G0)|H];[|tauto].
 destruct (xCarry st) eqn:Ec;[|left;exact (calm_two sts st Cl (lin3yb8_row.good_calm k 0 st G0 Ec) Ec)].
 pose proof (lin3yb8_row.carry_wide k 0 st G0 Ec) as Wd.
 destruct (kind_dec (kindOf k 1) Paid) as [Pd|Np];[left;exact (carry_two sts Cl Wd (proj1 (kind_paid k 1) Pd))|do 2 right;split;[exact (wide_isL 0 Wd)|intro Q;exact (Np (proj2 (kind_paid k 1) Q))]].
Qed.
End Kid.
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gapW n0 z : level (S n0)=z+7 -> 2<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAPW (level (S n0)).
Proof.
 intros Kz Z2 K4. destruct (step_wideW n0 z Kz Z2 K4) as [H|H];[left|right;exact H].
 intros src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
Theorem child_stepW k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAPW k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gapW (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* INSIDE THE OLDER LIST; what its one item becomes; false at two real child levels *)
Theorem gapW_12 k : KIDGAPW k -> lin3ya4_cover11.KIDGAP12 k.
Proof. unfold KIDGAPW,KIDROWSW,lin3ya4_cover11.KIDGAP12,lin3xy7_cover.KIDROWS11. tauto. Qed.
Theorem wide_up_gone k : 9<=k -> k mod 4=0 -> lin3ya4_cover10.KID_wide_up k -> lin3ex1_levels.stepAt k \/ KIDGAPW k.
Proof. intros K K4 _. exact (child_stepW k K K4). Qed.
Theorem gapW_false96 : ~KIDGAPW 96. Proof. intro G. exact (lin3ya4_cover11.gap12_false96 (gapW_12 96 G)). Qed.
Theorem gapW_false288 : ~KIDGAPW 288. Proof. intro G. exact (lin3ya4_cover11.gap12_false288 (gapW_12 288 G)). Qed.
