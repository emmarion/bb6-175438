(* lin3ya4_cover10, by hand (stage lin3ya4): THE CHILD COVER WITHOUT A PRICE GAP AT ROW TWO, over lin3xy6_cover.
   state_ten : a row from two up has a state (lin3xy6_rows.GoodK), or it is in GAP_missL, GAP_edge, or in the wide carry (lin3xv6_kind.row_high0 with 15 A <= 352 tops).  A date 0 mod 4 with 15 A over 352 tops always has a law (lin3ya4_high3.high_state).
   step_wide : row two a wide carry, the rows from three up any states, row three paid: the machine's step, or lowRoot8.
   KIDGAP10  = lin3xy6_cover.KIDGAP9 with GAP_carry_high cut to KID_wide_up: a wide carry from row three up.
   kid_or_gap10, child_step10 : NOTHING ASSUMED.   gap10_9 : KIDGAP10 implies KIDGAP9.   drop_high : what GAP_carry_high becomes.   gap10_false96, gap10_false288.
   No level cap, no number test as a premise.  It does not say that a level in a gap fails, nor that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3f27_fold lin3ya4_prop lin3ya4_car2 lin3e653_start lin3e668_law lin3xx7_cover lin3ya4_up0 lin3ya4_wide0 lin3ya4_wide1 lin3ya4_high3 lin3xy4_gate lin3xy6_cover lin3xy6_rows lin3xy6_prod lin3xy6_head lin3ya4_cover8 lin3ya4_prod lin3ya4_rt1 lin3ya4_again1 lin3ya6_rows lin3xw9_top lin3ya1_cond lin3ex1_levels lin3ya0_width lin3ya0_free lin3xy1_near lin3e772_index lin3xu0_walk lin3xx7_grow lin3xy0_row lin3f27_link lin3e565_tail lin3e223_place.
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
(* unpaid at a date 0 mod 4, over 5.5 tops, charge at most 352/15 tops *)
Definition wide_carry (k j:nat) : Prop := row_high0 k j /\ (15*lin3e772_index.chargeAt (dP (rD k j)) (price k j)<=352*top k j)%Z.
Definition KID_wide_up (k:nat) : Prop := exists j,1<=j /\ j+5<=k /\ wide_carry k j.
Definition KIDROWS10 (k:nat) : Prop := GAP_missL k \/ GAP_edge k \/ KID_wide_up k \/ lin3xy6_cover.GAP_next k.
Definition KIDGAP10 (k:nat) : Prop := KIDROWS10 k \/ KID_carry_next k \/ lin3xy6_cover.KID_low_root9 k.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation P := (lin3e223_place.upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Let Z1 : 1<=z := Nat.le_trans _ _ _ (Nat.le_succ_diag_r 1) Z2.
Hypothesis K4 : k mod 4=0.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
Theorem state_ten j : j+5<=k -> (exists st,GoodK k j st /\ (row_high2 k j \/ row_high0 k j \/ st=Old (kindE k j))) \/ wide_carry k j \/ GAP_missL k \/ GAP_edge k.
Proof.
 intro J. pose proof (lin3xv6_cover.c24 n0 z Kz) as C2. pose proof (lin3xy6_cover.low_not n0 z Kz Z2 K4) as Low. assert (H:forall i,j=S i -> 13<=rU k i) by (intros i E;apply Low;lia).
 destruct (fact_ofE k j K ltac:(lia) C2 H) as [A|[A|[A|[A|[A|F]]]]].
 - exfalso. pose proof (Low j J). unfold row_low in A. lia.
 - do 2 right. left. exists j. exact (conj J A).
 - do 3 right. exists j. exact (conj J A).
 - left. pose proof A as (Jm & M & Cap & Hi). destruct (lin3xy6_rows.low_state k j K ltac:(lia) C2 H (Low j J) Jm ltac:(pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia) Cap Hi (or_introl M)) as (st & G & _).
   exists st. exact (conj G (or_introl A)).
 - destruct (Z_lt_le_dec (352*top k j) (15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))) as [L|L];[left|right;left;exact (conj A L)].
   destruct (lin3ya4_high3.high_state k j K J C2 H (Low j J) A L) as (Sl & f & G). exists (Law Sl f). exact (conj G (or_intror (or_introl A))).
 - left. exists (Old (kindE k j)). split;[exact (lin3xy6_rows.good_old k j F)|do 2 right;reflexivity].
Qed.
Lemma states_up len : len<=2+z -> (exists sts,forall i,1<=i<1+len -> GoodK k i (sts i)) \/ KIDROWS10 k.
Proof.
 induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 destruct (state_ten (1+len) ltac:(lia)) as [(st & H & _)|H].
 - left. exists (fun i=>if Nat.eqb i (1+len) then st else sts i). intros i I. destruct (Nat.eqb_spec i (1+len)) as [->|Ne];[exact H|exact (G i ltac:(lia))].
 - right. unfold KIDROWS10. destruct H as [H|H];[|tauto]. do 2 right. left. exists (1+len). split;[lia|]. split;[lia|exact H].
Qed.
(* the rows from three up *)
Theorem clean_up : (exists sts,lin3ya4_up0.CleanU n0 z sts) \/ KIDROWS10 k.
Proof.
 pose proof (lin3xw9_top.top_dates k ltac:(clear -Kz Z2;lia)) as D. destruct (states_up (2+z) (le_n _)) as [(sts & G)|G];[|tauto].
 assert (Nx:forall len,len<=2+z -> (forall j,1<=j<1+len -> xCarry (sts j)=true -> sts (S j)=Old (Reg Paid)) \/ KIDROWS10 k).
 { induction len as [|len IH];intro Ln;[left;intros j J;lia|]. destruct (IH ltac:(lia)) as [A|A];[|right;exact A].
   destruct (xCarry (sts (1+len))) eqn:Ec.
   - pose proof (lin3xy6_cover.carry_isL n0 (1+len) _ (G (1+len) ltac:(lia)) Ec) as Cj. pose proof (lin3xy6_cover.carry_top n0 z Kz Z2 K4 (1+len) D Cj ltac:(lia)) as Lo.
     destruct (kind_dec (kindOf k (S (1+len))) Paid) as [Q|Q].
     + left. intros j J H. destruct (Nat.eq_dec j (1+len)) as [->|Ne];[exact (lin3xy6_cover.paid_is n0 z Kz (S (1+len)) _ ltac:(lia) (G (S (1+len)) ltac:(lia)) (proj1 (kind_paid _ _) Q))|exact (A j ltac:(lia) H)].
     + right. do 3 right. exists (1+len). split;[lia|]. split;[lia|]. split;[exact Cj|intro R;exact (Q (proj2 (kind_paid _ _) R))].
   - left. intros j J H. destruct (Nat.eq_dec j (1+len)) as [->|Ne];[rewrite Ec in H;discriminate H|exact (A j ltac:(lia) H)]. }
 destruct (Nx (2+z) (le_n _)) as [A|A];[|tauto]. left. exists sts. split;[intros i I;exact (G i ltac:(lia))|]. split;[|split;[intros j J;exact (A j ltac:(lia))|exact D]].
 intros i E I. destruct i as [|i];[exact Z1|]. exact (lin3xy6_cover.carry_top n0 z Kz Z2 K4 (S i) D (lin3xy6_cover.carry_isL n0 (S i) _ (G (S i) ltac:(lia)) E) I).
Qed.
Lemma even_two : wide_carry k 0 -> lin3xy4_gate.wideRow k 0.
Proof.
 intros ((Jm & M4 & Cap & _) & Ch). pose proof (lin3xy6_cover.low_not n0 z Kz Z2 K4 0 ltac:(clear -Kz;lia)) as U.
 assert (Ev:rU k 0 mod 2=0) by (clear -M4;pose proof (Nat.div_mod_eq (rU k 0) 4);pose proof (Nat.div_mod_eq (rU k 0) 2);pose proof (Nat.mod_upper_bound (rU k 0) 2 ltac:(lia));lia).
 pose proof (zero_low k 0 K ltac:(clear -Kz;lia) (lin3xv6_cover.c24 n0 z Kz) ltac:(intros i Q;discriminate Q)) as Z0.
 split;[|exact (conj M4 Ch)].
 exact (lin3xy6_rows.even_row k 0 K ltac:(clear -Kz;lia) U Jm (saved_pos k 0 (rM k 0-1) K ltac:(clear -Kz;lia) ltac:(clear -U Jm;lia) Z0) Ev Cap).
Qed.
(* ROW TWO A WIDE CARRY *)
Theorem step_wide sts : lin3ya4_up0.CleanU n0 z sts -> lin3xy4_gate.wideRow k 0 -> paid k 1 -> lin3xy6_prod.Step n0 z \/ lowRoot8 k.
Proof.
 intros Cl Wd Pd. pose proof Cl as (G & _). pose proof (G 1 ltac:(lia)) as G1. pose proof (lin3xy6_cover.paid_is n0 z Kz 1 _ ltac:(clear -Kz;lia) G1 Pd) as E1.
 pose proof (lin3xx7_cover.factX k 1 _ (proj1 G1)) as F1. assert (Lt3:rU k 1<rM k 1) by (rewrite E1 in F1;exact (proj1 F1)).
 pose proof (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)) as Far. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 assert (Rs:lin3xy6_rows.Raised k 1 true lin3f27_link.FE (sts 1)) by (intros _;exact (conj E1 (conj eq_refl (lin3ya4_wide1.raises_three n0 z Kz Wd)))).
 assert (Sp:forall b T,xrowsB k 1 b (rowsX k sts 1 (2+z)) T=xrowB k 1 b (sts 1) (xrowsB k 2 (xCarry (sts 1)) (rowsX k sts 2 (S z)) T)) by (intros b T;change (2+z) with (S (S z));rewrite lin3xx7_grow.rowsX_S;reflexivity).
 destruct (lin3ya4_cover8.root_kinds8 n0 z Kz Z2 K4) as [(u & B & f & lo & Ra)|[(M & H)|T]];[left|left|right;exact T];destruct (lin3ya4_cover8.rear_all n0 z Kz K4) as (hh & cb & (Sz & TD & Law & Stop)).
 - refine (lin3ya4_up0.step_U n0 z Kz Z2 sts Cl K4 _ _ hh cb (lin3ya4_rt1.overTail k u B (rowsRuns [rowV k 0 false Carry]) TD) _ 22%Z _ true ltac:(lia) Sz (le_n _) Rs _ (lin3ya4_wide1.head_carryB n0 z Kz Z1 u lo B f Ra TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Wd Far)).
   intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_wide0.cross_wide n0 _ _ mid K Wd F1 Lt3 Bt) as (m1 & Run1 & At). rewrite <-Sp in At.
   destruct Ra as (_ & _ & RL & _). destruct (RL _ m1 At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
   exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
 - refine (lin3ya4_up0.step_U n0 z Kz Z2 sts Cl K4 lin3ya4_prop.none lin3ya4_prop.none hh cb (lin3ya4_again1.lateTail n0 (rowsRuns [rowV k 0 true Carry]) TD) _ 22%Z lin3f27_link.FE true ltac:(lia) Sz (le_n _) Rs _ _).
   + intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_wide0.cross_wide n0 _ _ mid K Wd F1 Lt3 Bt) as (m1 & Run1 & At). rewrite <-Sp in At. pose proof (proj1 Wd) as (Ev & _ & _ & _ & Tl & _).
     destruct (lin3ya4_again1.root_again n0 z Kz M H _ _ m1 (lin3ya6_rows.row_again k (lin3xu0_walk.bareSlot k 0) _ K Ev Tl) At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
     exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
   + assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
     assert (R1:rM k 1<=finalK k/2).
     { change (rM k 1) with (lin3e565_tail.thirdLength (rU k 0)). unfold lin3e565_tail.thirdLength. change (rM k 0) with (S (finalK k)) in Far. pose proof (Nat.Div0.mul_div_le (rU k 0-9) 4). apply Nat.div_le_lower_bound;lia. }
     exact (lin3ya4_again1.head_again n0 z Kz Z1 M H _ _ _ (lin3ya4_car2.slack k) TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M H)) Cq (lin3ya4_wide1.read_late n0 z Kz Z1 M H Wd Far)
      ltac:(rewrite Sl;change (rM k 0) with (S (finalK k)) in *;change (rU k 0) with (lin3e653_start.horizonX k) in *;replace (S (finalK k)-lin3e653_start.horizonX k) with (S (finalK k-lin3e653_start.horizonX k)) by lia;clear -R1;unfold Pnx;lia)).
Qed.
Lemma high_carries : row_high0 k 0 -> carries k 0.
Proof.
 intros (Jm & M4 & Cap & _). split;[clear -Jm;lia|]. split;[exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k 0 K ltac:(clear -Kz;lia)))|exact M4].
Qed.
(* ROW TWO WITH A STATE: lin3xy6_cover.step_K9, a law of any origin *)
Theorem step_state sts st : lin3ya4_up0.CleanU n0 z sts -> GoodK k 0 st -> row_high2 k 0 \/ row_high0 k 0 \/ st=Old (kindE k 0) -> lin3xy6_prod.Step n0 z \/ KID_carry_next k \/ lin3xy6_cover.KID_low_root9 k.
Proof.
 intros (G & N & A & D) G0 Hs. unfold lin3xy6_cover.KID_low_root9. set (s1:=fun i=>match i with 0 => st | S _ => sts i end).
 destruct (xCarry st) eqn:Ec.
 - pose proof (lin3xy6_cover.carry_isL n0 0 _ G0 Ec) as Cy. destruct (kind_dec (kindOf k 1) Paid) as [Pd|Np];[|right;left;split;[exact Cy|intro Q;exact (Np (proj2 (kind_paid k 1) Q))]].
   pose proof (lin3xy6_cover.paid_is n0 z Kz 1 _ ltac:(clear -Kz;lia) (G 1 ltac:(lia)) (proj1 (kind_paid k 1) Pd)) as E1.
   assert (Cl:lin3xy6_prod.CleanK n0 z s1).
   { split;[intros [|i] I;[exact G0|exact (G (S i) ltac:(lia))]|]. split;[intros [|i] E I;[exact Z1|exact (N (S i) E I)]|]. split;[|exact D]. intros [|i] I E;[exact E1|exact (A (S i) ltac:(lia) E)]. }
   destruct (lin3xy6_head.head_carry n0 z Kz Z2 K4 s1 Cl Ec) as [H|H];[left;exact (lin3xy6_prod.step_carryK n0 z Kz Z2 s1 Cl K4 Ec H)|tauto].
 - assert (Cl:lin3xy6_prod.CleanK n0 z s1).
   { split;[intros [|i] I;[exact G0|exact (G (S i) ltac:(lia))]|]. split;[intros [|i] E I;[exact Z1|exact (N (S i) E I)]|]. split;[|exact D]. intros [|i] I E;[cbn in E;rewrite Ec in E;discriminate E|exact (A (S i) ltac:(lia) E)]. }
   assert (Go:lin3xy6_prod.HeadAt n0 -> lin3xy6_prod.Step n0 z) by exact (lin3xy6_prod.step_K n0 z Kz Z2 s1 Cl K4).
   destruct st as [s|Sl f0].
   + destruct G0 as ((_ & Es & GE) & _). destruct (leans_dec k 0) as [L|L].
     * destruct (lin3xy6_head.head_lean n0 z Kz Z2 K4 GE L) as [H|H];[left;exact (Go H)|tauto].
     * left. apply Go. refine (lin3xy6_head.head_plain n0 z Kz Z2 K4 (proj1 (proj2 GE) L) _). intro Kc. rewrite (kindE_reg k 0 L),Kc in Es. rewrite Es in Ec. discriminate Ec.
   + destruct (lin3xy6_head.head_law n0 z Kz Z2 K4 Sl f0 G0) as [H|H];[left;exact (Go H)|].
     right. right. split;[|exact H]. destruct Hs as [Hs|[Hs|Hs]];[tauto| |discriminate Hs]. destruct (leans_dec k 0) as [L|L];[tauto|left;exact (conj (high_carries Hs) L)].
Qed.
Theorem step_ten : lin3xy6_prod.Step n0 z \/ KIDGAP10 k.
Proof.
 unfold KIDGAP10. destruct clean_up as [(sts & Cl)|R];[|tauto]. destruct (state_ten 0 ltac:(clear -Kz;lia)) as [(st & G0 & Hs)|[W|H]].
 - destruct (step_state sts st Cl G0 Hs) as [H|H];tauto.
 - pose proof (high_carries (proj1 W)) as Cy.
   assert (L:~leans k 0).
   { intros (_ & _ & _ & E). destruct W as ((_ & M4 & _) & Ch). specialize (E ltac:(clear -M4;pose proof (Nat.div_mod_eq (rU k 0) 4);pose proof (Nat.div_mod_eq (rU k 0) 2);pose proof (Nat.mod_upper_bound (rU k 0) 2 ltac:(lia));lia)).
     unfold lin3e772_index.chargeAt in Ch. assert (X0:(0<top k 0)%Z) by (unfold top;apply Z.pow_pos_nonneg;lia). clear -Ch E X0. lia. }
   destruct (kind_dec (kindOf k 1) Paid) as [Pd|Np];[|right;right;left;split;[exact (conj Cy L)|intro Q;exact (Np (proj2 (kind_paid k 1) Q))]].
   destruct (step_wide sts Cl (even_two W) (proj1 (kind_paid k 1) Pd)) as [H|H];[left;exact H|right;right;right;exact (conj (or_introl (conj Cy L)) H)].
 - right. left. unfold KIDROWS10. tauto.
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap10 n0 z : level (S n0)=z+7 -> 2<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP10 (level (S n0)).
Proof.
 intros Kz Z2 K4. destruct (step_ten n0 z Kz Z2 K4) as [H|H];[left|right;exact H].
 intros src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
Theorem child_step10 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP10 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap10 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* INSIDE THE OLDER LIST; what its one item becomes; false at two real child levels *)
Theorem gap10_9 k : KIDGAP10 k -> lin3xy6_cover.KIDGAP9 k.
Proof.
 assert (H:KID_wide_up k -> GAP_carry_high k) by (intros (j & _ & J & Q & _);exists j;exact (conj J Q)).
 unfold KIDGAP10,KIDROWS10,lin3xy6_cover.KIDGAP9,lin3xy6_cover.KIDROWS9. tauto.
Qed.
Theorem drop_high k : 9<=k -> k mod 4=0 -> GAP_carry_high k -> ~KID_wide_up k -> lin3ex1_levels.stepAt k \/ GAP_missL k \/ GAP_edge k \/ lin3xy6_cover.GAP_next k \/ KID_carry_next k \/ lin3xy6_cover.KID_low_root9 k.
Proof. intros K K4 _ N. destruct (child_step10 k K K4) as [H|H];[tauto|]. unfold KIDGAP10,KIDROWS10 in H. tauto. Qed.
Theorem gap10_false96 : ~KIDGAP10 96. Proof. intro G. exact (lin3xy6_cover.gap9_false96 (gap10_9 96 G)). Qed.
Theorem gap10_false288 : ~KIDGAP10 288. Proof. intro G. exact (lin3xy6_cover.gap9_false288 (gap10_9 288 G)). Qed.
