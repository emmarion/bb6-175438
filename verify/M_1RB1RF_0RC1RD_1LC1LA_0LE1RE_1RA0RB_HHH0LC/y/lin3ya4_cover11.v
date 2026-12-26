(* lin3ya4_cover11, by hand (stage lin3ya4): THE CHILD COVER WITHOUT THE LOW ROOTS, over lin3xy7_cover.
   low_root  : every root of lin3ya4_cover8.lowRoot8 (First without its seed gap; not First and full; not First and empty) is lin3ya4_seed0.RootAt.
   step_low  : under a low root, row two in ANY state, the rows from three up in any state: the machine's step, or a gap of the rows, or KID_carry_next.
   KIDGAP12  = lin3xy7_cover.KIDGAP11 without KID_low_root9: NO GAP OF A ROOT IS LEFT ON THE CHILD.
   child_step12 : NOTHING ASSUMED.   gap12_11 : KIDGAP12 implies KIDGAP11.   low_root_gone : what KID_low_root9 becomes.   gap12_false96, gap12_false288.
   No level cap, no number test as a premise.  It does not say that a level in a gap fails, nor that the machine never halts. *)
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
Definition KIDGAP12 (k:nat) : Prop := lin3xy7_cover.KIDROWS11 k \/ KID_carry_next k.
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
Theorem low_root : lowRoot8 k -> exists u m B f lo,lin3ya4_seed0.RootAt n0 u m B f lo.
Proof.
 intro T. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _). pose proof (lin3ya1_gaps.scale64 k K) as Pk.
 destruct T as [(F & Ng)|(NF & [T|(Ev & XA)])].
 - destruct (lin3ya4_seed0.at_first n0 z Kz Pk C12 F Ng) as (B & f & R). do 5 eexists. exact R.
 - assert (Fl:lin3e696_last.rootFull k C) by (unfold lin3e696_last.rootFull;cbv zeta;rewrite lin3i08_join.root_scale;exact T).
   assert (M:C mod 4=1 \/ C mod 4=3).
   { destruct (lin3ya4_prop.mod4 C) as [M|[M|[M|M]]];[exfalso|left;exact M|exfalso|right;exact M].
     all:apply NF;left;unfold lin3e696_last.rootFull in Fl;cbv zeta in Fl;rewrite (lin3xw1_cover.even_marker n0 z) in Fl;[exact Fl|exact Kz|exact Z1|].
     all:pose proof (Nat.div_mod_eq C 4) as D4;rewrite M in D4;symmetry.
     - apply (Nat.mod_unique C 2 (2*(C/4)) 0);[clear;lia|clear -D4;lia].
     - apply (Nat.mod_unique C 2 (2*(C/4)+1) 0);[clear;lia|clear -D4;lia]. }
   destruct (lin3ya4_seed0.at_full n0 z Kz Pk C12 NF Fl M) as (B & f & R). do 5 eexists. exact R.
 - destruct (lin3ya4_seed0.at_empty n0 z Kz Pk C12 (conj Ev XA)) as (B & f & R). do 5 eexists. exact R.
Qed.
(* row two a carry, 15 A <= 352 tops, row three paid: lin3ya4_cover10.step_wide under RootAt *)
Theorem step_wideA sts u m B f lo : lin3ya4_seed0.RootAt n0 u m B f lo -> lin3ya4_up0.CleanU n0 z sts -> lin3xy4_gate.wideRow k 0 -> paid k 1 -> lin3xy6_prod.Step n0 z.
Proof.
 intros Ra Cl Wd Pd. pose proof Cl as (G & _). pose proof (G 1 ltac:(lia)) as G1. pose proof (lin3xy6_cover.paid_is n0 z Kz 1 _ ltac:(clear -Kz;lia) G1 Pd) as E1.
 pose proof (lin3xx7_cover.factX k 1 _ (proj1 G1)) as F1. assert (Lt3:rU k 1<rM k 1) by (rewrite E1 in F1;exact (proj1 F1)).
 pose proof (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)) as Far. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 assert (Rs:lin3xy6_rows.Raised k 1 true lin3f27_link.FE (sts 1)) by (intros _;exact (conj E1 (conj eq_refl (lin3ya4_wide1.raises_three n0 z Kz Wd)))).
 assert (Sp:forall b T,xrowsB k 1 b (rowsX k sts 1 (2+z)) T=xrowB k 1 b (sts 1) (xrowsB k 2 (xCarry (sts 1)) (rowsX k sts 2 (S z)) T)) by (intros b T;change (2+z) with (S (S z));rewrite lin3xx7_grow.rowsX_S;reflexivity).
 destruct (lin3ya4_cover8.rear_all n0 z Kz K4) as (hh & cb & (Sz & TD & Law & Stop)).
 refine (lin3ya4_up0.step_U n0 z Kz Z2 sts Cl K4 _ _ hh cb (lin3ya4_seed1.overT k u m B (rowsRuns [rowV k 0 false Carry]) TD) _ 22%Z _ true ltac:(lia) Sz (le_n _) Rs _ (lin3ya4_seed1.head_carryB n0 z Kz Z2 u m lo B f Ra TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Wd Far)).
 intros X0 mid Bt. rewrite Sp in Bt. destruct (lin3ya4_wide0.cross_wide n0 _ _ mid K Wd F1 Lt3 Bt) as (m1 & Run1 & At). rewrite <-Sp in At.
 destruct Ra as (_ & _ & RL & _). destruct (RL _ m1 At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
Qed.
Theorem step_low : lowRoot8 k -> lin3xy6_prod.Step n0 z \/ KIDROWS10 k \/ KID_carry_next k.
Proof.
 intro Lr. destruct (low_root Lr) as (u & m & B & f & lo & Ra). destruct (lin3ya4_cover10.clean_up n0 z Kz Z2 K4) as [(sts & Cl)|R];[|tauto].
 assert (Wide:lin3xy4_gate.wideRow k 0 -> carriesL k 0 -> lin3xy6_prod.Step n0 z \/ KID_carry_next k).
 { intros Wd Cy. destruct (kind_dec (kindOf k 1) Paid) as [Pd|Np];[left;exact (step_wideA sts u m B f lo Ra Cl Wd (proj1 (kind_paid k 1) Pd))|right;split;[exact Cy|intro Q;exact (Np (proj2 (kind_paid k 1) Q))]]. }
 destruct (lin3ya4_cover10.state_ten n0 z Kz Z2 K4 0 ltac:(clear -Kz;lia)) as [(st & G0 & Hs)|[W|H]].
 - destruct (xCarry st) eqn:Ec.
   + pose proof (lin3xy6_cover.carry_isL n0 0 _ G0 Ec) as Cy. pose proof (lin3xx7_cover.factX k 0 _ (proj1 G0)) as F0. rewrite (carry_is _ Ec) in F0. destruct F0 as (Ev & M4 & _ & Ch).
     destruct (Wide (conj Ev (conj M4 Ch)) Cy);tauto.
   + destruct Cl as (G & N & A & D). set (s1:=fun i=>match i with 0 => st | S _ => sts i end).
     assert (C1:lin3xy6_prod.CleanK n0 z s1).
     { split;[intros [|i] I;[exact G0|exact (G (S i) ltac:(lia))]|]. split;[intros [|i] E I;[exact Z1|exact (N (S i) E I)]|]. split;[|exact D]. intros [|i] I E;[cbn in E;rewrite Ec in E;discriminate E|exact (A (S i) ltac:(lia) E)]. }
     left. apply (lin3xy6_prod.step_K n0 z Kz Z2 s1 C1 K4). destruct st as [s|Sl f0].
     * destruct G0 as ((_ & Es & GE) & _). destruct (leans_dec k 0) as [L|L].
       -- exact (lin3xy6_head.from_part n0 z Kz K4 (lin3ya4_seed1.part_leanA n0 z Kz Z2 u m lo B f Ra (lin3ya4_cover8.lean_fact n0 GE L))).
       -- refine (lin3xy6_head.head_plain n0 z Kz Z2 K4 (proj1 (proj2 GE) L) _). intro Kc. rewrite (kindE_reg k 0 L),Kc in Es. rewrite Es in Ec. discriminate Ec.
     * exact (lin3xy6_head.from_part n0 z Kz K4 (lin3ya4_seed1.part_lawA n0 z Kz Z2 u m lo B f Ra Sl f0 G0)).
 - pose proof (lin3ya4_cover10.high_carries n0 z Kz (proj1 W)) as Cy.
   assert (L:~leans k 0).
   { intros (_ & _ & _ & E). destruct W as ((_ & M4 & _) & Ch). specialize (E ltac:(clear -M4;pose proof (Nat.div_mod_eq (rU k 0) 4);pose proof (Nat.div_mod_eq (rU k 0) 2);pose proof (Nat.mod_upper_bound (rU k 0) 2 ltac:(lia));lia)).
     unfold lin3e772_index.chargeAt in Ch. assert (X0:(0<top k 0)%Z) by (unfold top;apply Z.pow_pos_nonneg;lia). clear -Ch E X0. lia. }
   destruct (Wide (lin3ya4_cover10.even_two n0 z Kz Z2 K4 W) (conj Cy L));tauto.
 - right. left. unfold lin3ya4_cover10.KIDROWS10. tauto.
Qed.
Theorem step_twelve : lin3xy6_prod.Step n0 z \/ KIDGAP12 k.
Proof.
 unfold KIDGAP12.
 assert (R:KIDROWS10 k -> lin3xy7_cover.KIDROWS11 k).
 { pose proof (lin3xy7_cover.missL_split k ltac:(clear -Kz Z2;lia)). pose proof (lin3xy7_cover.edge_short k ltac:(clear -Kz Z2;lia)). unfold lin3ya4_cover10.KIDROWS10,lin3xy7_cover.KIDROWS11. tauto. }
 destruct (lin3ya4_cover10.step_ten n0 z Kz Z2 K4) as [H|[H|[H|(_ & H)]]];[tauto|tauto|tauto|]. destruct (step_low H) as [G|[G|G]];tauto.
Qed.
End Kid.
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap12 n0 z : level (S n0)=z+7 -> 2<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP12 (level (S n0)).
Proof.
 intros Kz Z2 K4. destruct (step_twelve n0 z Kz Z2 K4) as [H|H];[left|right;exact H].
 intros src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
Theorem child_step12 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP12 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap12 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* INSIDE THE OLDER LIST; what its one item becomes; false at two real child levels *)
Theorem gap12_11 k : KIDGAP12 k -> lin3xy7_cover.KIDGAP11 k.
Proof. unfold KIDGAP12,lin3xy7_cover.KIDGAP11. tauto. Qed.
Theorem low_root_gone k : 9<=k -> k mod 4=0 -> lin3xy6_cover.KID_low_root9 k -> lin3ex1_levels.stepAt k \/ lin3xy7_cover.KIDROWS11 k \/ KID_carry_next k.
Proof. intros K K4 _. destruct (child_step12 k K K4) as [H|H];[tauto|]. unfold KIDGAP12 in H. tauto. Qed.
Theorem gap12_false96 : ~KIDGAP12 96. Proof. intro G. exact (lin3xy7_cover.gap11_false96 (gap12_11 96 G)). Qed.
Theorem gap12_false288 : ~KIDGAP12 288. Proof. intro G. exact (lin3xy7_cover.gap11_false288 (gap12_11 288 G)). Qed.
