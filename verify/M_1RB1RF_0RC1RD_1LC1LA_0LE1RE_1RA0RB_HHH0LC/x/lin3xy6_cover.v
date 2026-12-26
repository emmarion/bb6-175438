(* lin3xy6_cover, by hand (stage lin3xy6): THE CHILD COVER WITH A CARRY AT ANY ROW, THE SPENT ROW AT A HIGH PRICE, AND LEANING ROWS ANYWHERE.
   Against lin3ya4_cover8.KIDGAP8 = KIDROWS8 \/ KID_carry_next \/ KID_low_root8 (and lin3ya1_end.childR, the same list):
     KID_carry_up    : gone when the row above is paid (GAP_next is what is left: the row above is not paid);
     GAP_spent_high  : gone (left only at row two under the low root, inside KID_low_root9);
     KID_three_carry : as KID_carry_up;   KID_lean_up, KID_row_low : gone;   a spent row three asks nothing of the root.
   KIDROWS9 = GAP_missL \/ GAP_edge \/ GAP_carry_high \/ GAP_next, and KIDROWS9 implies KIDROWS8 (rows9_8).
   states_K : a state for every row, or KIDROWS9.   clean_K : lin3xy6_prod.CleanK, or KIDROWS9, or KID_carry_next.   step_K9 : the step, or KIDGAP9.
   kid_or_gap9, child_step9 : NOTHING ASSUMED.   drop_carry_up, drop_spent_high, gap8_drop : the removal theorems.   gap9_8, gap9_childR : inclusion.   gap9_false96, gap9_false288.
   No level cap, no number test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3xy6_rows lin3xy6_prod lin3xy6_head lin3ya4_cover8 lin3xw3_low lin3xw9_top lin3xv6_cover lin3ya1_cond lin3ex1_levels lin3ya0_width lin3ya0_free lin3xx7_cover lin3xx7_law lin3e671_law lin3e221_loop.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xx7_state lin3xw1_cover lin3ya4_cover6.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation lowRoot8 := lin3ya4_cover8.lowRoot8.
Local Opaque lin3e671_law.rootDate.
(* a carry whose row above is not paid, from row three on *)
Definition GAP_next (k:nat) : Prop := exists j,1<=j /\ j+5<=k /\ carriesL k j /\ ~paid k (S j).
Definition KID_low_root9 (k:nat) : Prop := (carriesL k 0 \/ leans k 0 \/ row_high2 k 0) /\ lowRoot8 k.
Definition KIDROWS9 (k:nat) : Prop := GAP_missL k \/ GAP_edge k \/ GAP_carry_high k \/ GAP_next k.
Definition KIDGAP9 (k:nat) : Prop := KIDROWS9 k \/ KID_carry_next k \/ KID_low_root9 k.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Hypothesis K4 : k mod 4=0.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma low_not j : j+5<=k -> 13<=rU k j.
Proof. intro J. pose proof (lin3xw3_low.no_low13 k z j Kz J). lia. Qed.
Theorem state_one j : j+5<=k -> (exists st,GoodK k j st /\ (row_high2 k j \/ st=Old (kindE k j))) \/ KIDROWS9 k.
Proof.
 intro J. pose proof (lin3xv6_cover.c24 n0 z Kz) as C2. assert (H:forall i,j=S i -> 13<=rU k i) by (intros i E;apply low_not;lia).
 destruct (fact_ofE k j K ltac:(lia) C2 H) as [A|[A|[A|[A|[A|F]]]]].
 - exfalso. pose proof (low_not j J). unfold row_low in A. lia.
 - right. left. exists j. exact (conj J A).
 - right. right. left. exists j. exact (conj J A).
 - left. pose proof A as (Jm & M & Cap & Hi). destruct (lin3xy6_rows.low_state k j K ltac:(lia) C2 H (low_not j J) Jm ltac:(pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia) Cap Hi (or_introl M)) as (st & G & _).
   exists st. exact (conj G (or_introl A)).
 - right. do 2 right. left. exists j. exact (conj J A).
 - left. exists (Old (kindE k j)). split;[exact (lin3xy6_rows.good_old k j F)|right;reflexivity].
Qed.
Theorem states_K len : len<=3+z -> (exists sts,forall i,i<len -> GoodK k i (sts i) /\ (row_high2 k i \/ sts i=Old (kindE k i))) \/ KIDROWS9 k.
Proof.
 induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 destruct (state_one len ltac:(lia)) as [(st & H)|H];[|right;exact H].
 left. exists (fun i=>if Nat.eqb i len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact H|exact (G i ltac:(lia))].
Qed.
Lemma carry_top i : topDates k -> carriesL k i -> i<3+z -> S i<=z.
Proof.
 intros (D0 & D1 & D2 & D3 & D4) ((N & P & M) & _) I.
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 destruct (Nat.eq_dec i z) as [->|];[lia|]. destruct (Nat.eq_dec i (S z)) as [->|];[lia|]. destruct (Nat.eq_dec i (S (S z))) as [->|];[contradiction|]. lia.
Qed.
Lemma carry_isL j st : GoodK k j st -> xCarry st=true -> carriesL k j.
Proof. intros (G & _) E. pose proof (carry_is _ E) as Q. rewrite Q in G. destruct G as (_ & Es & _). exact (proj1 (carryE_iff n0 j) (eq_sym Es)). Qed.
Lemma paid_is j st : j+4<=k -> GoodK k j st -> paid k j -> st=Old (Reg Paid).
Proof. intros J (G & _) P. exact (lin3xx7_cover.paidX k j st K J G P). Qed.
Theorem clean_K : (exists sts,lin3xy6_prod.CleanK n0 z sts /\ (row_high2 k 0 \/ sts 0=Old (kindE k 0))) \/ KIDROWS9 k \/ KID_carry_next k.
Proof.
 pose proof (lin3xw9_top.top_dates k ltac:(clear -Kz Z2;lia)) as D. destruct (states_K (3+z) (le_n _)) as [(sts & G)|G];[|tauto].
 assert (Nx:forall len,len<=3+z -> (forall j,j<len -> xCarry (sts j)=true -> sts (S j)=Old (Reg Paid)) \/ KIDROWS9 k \/ KID_carry_next k).
 { induction len as [|len IH];intro Ln;[left;intros j J;lia|]. destruct (IH ltac:(lia)) as [A|A];[|right;exact A].
   destruct (xCarry (sts len)) eqn:Ec.
   - pose proof (carry_isL len _ (proj1 (G len ltac:(lia))) Ec) as Cj. pose proof (carry_top len D Cj ltac:(lia)) as Lo. destruct (kind_dec (kindOf k (S len)) Paid) as [P|P].
     + left. intros j J H. destruct (Nat.eq_dec j len) as [->|Ne];[exact (paid_is (S len) _ ltac:(lia) (proj1 (G (S len) ltac:(lia))) (proj1 (kind_paid _ _) P))|exact (A j ltac:(lia) H)].
     + right. assert (Np:~paid k (S len)) by (intro Q;exact (P (proj2 (kind_paid _ _) Q))). destruct len as [|m];[right;exact (conj Cj Np)|left]. do 3 right. exists (S m). split;[lia|]. split;[lia|exact (conj Cj Np)].
   - left. intros j J H. destruct (Nat.eq_dec j len) as [->|Ne];[rewrite Ec in H;discriminate H|exact (A j ltac:(lia) H)]. }
 destruct (Nx (3+z) (le_n _)) as [A|A];[|tauto]. left. exists sts. split;[|exact (proj2 (G 0 ltac:(lia)))].
 split;[intros i I;exact (proj1 (G i I))|]. split;[intros i E I;exact (carry_top i D (carry_isL i _ (proj1 (G i I)) E) I)|]. exact (conj A D).
Qed.
Theorem step_K9 : lin3xy6_prod.Step n0 z \/ KIDGAP9 k.
Proof.
 unfold KIDGAP9,KID_low_root9. destruct clean_K as [(sts & Cl & Hs)|R];[|tauto]. pose proof Cl as (G & _). pose proof (G 0 ltac:(lia)) as G0.
 destruct (xCarry (sts 0)) eqn:Ec.
 - pose proof (carry_isL 0 _ G0 Ec) as Cy. destruct (lin3xy6_head.head_carry n0 z Kz Z2 K4 sts Cl Ec) as [H|H];[left;exact (lin3xy6_prod.step_carryK n0 z Kz Z2 sts Cl K4 Ec H)|tauto].
 - assert (Go:lin3xy6_prod.HeadAt n0 -> lin3xy6_prod.Step n0 z) by exact (lin3xy6_prod.step_K n0 z Kz Z2 sts Cl K4).
   destruct (sts 0) as [s|Sl f0] eqn:E0.
   + destruct G0 as ((_ & Es & GE) & _). destruct (leans_dec k 0) as [L|L].
     * destruct (lin3xy6_head.head_lean n0 z Kz Z2 K4 GE L) as [H|H];[left;exact (Go H)|tauto].
     * left. apply Go. refine (lin3xy6_head.head_plain n0 z Kz Z2 K4 (proj1 (proj2 GE) L) _). intro Kc. rewrite (kindE_reg k 0 L),Kc in Es. rewrite Es in Ec. discriminate Ec.
   + destruct Hs as [Hs|Hs];[|discriminate Hs]. destruct (lin3xy6_head.head_law n0 z Kz Z2 K4 Sl f0 G0) as [H|H];[left;exact (Go H)|tauto].
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap9 n0 z : level (S n0)=z+7 -> 2<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP9 (level (S n0)).
Proof.
 intros Kz Z2 K4. destruct (step_K9 n0 z Kz Z2 K4) as [H|H];[left|right;exact H].
 intros src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
Theorem child_step9 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP9 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap9 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
(* INSIDE THE LIST OF lin3ya4_cover8, AND OF THE FINAL THEOREM (gap9_childR: the text of lin3ya1_end.childR written out, so that lin3ya1_end can import this file) *)
Theorem rows9_8 k : KIDROWS9 k -> lin3ya4_cover8.KIDROWS8 k.
Proof.
 unfold KIDROWS9,lin3ya4_cover8.KIDROWS8,lin3ya4_cover8.KID_three_carry,KID_carry_up. intros [H|[H|[H|(j & J1 & J & (Cy & _) & _)]]];[tauto|tauto|tauto|].
 destruct (Nat.eq_dec j 1) as [->|Ne];[tauto|]. do 6 right. left. exists j. split;[lia|exact (conj J Cy)].
Qed.
Theorem gap9_8 k : 5<=k -> KIDGAP9 k -> lin3ya4_cover8.KIDGAP8 k.
Proof.
 intros K [H|[H|(H & T)]];[left;exact (rows9_8 k H)|right;left;exact H|]. destruct H as [H|[H|H]];[right;right;split;[tauto|exact T]|right;right;split;[tauto|exact T]|].
 left. unfold lin3ya4_cover8.KIDROWS8. do 3 right. left. exists 0. exact (conj K H).
Qed.
Theorem gap9_childR k : 9<=k -> KIDGAP9 k -> GAP_missL k \/ KID_lean_up k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ lin3ya4_cover8.KID_three_carry k \/ KID_carry_up k \/ KID_carry_next k \/ lin3ya4_cover8.KID_low_root8 k.
Proof.
 intros K H. assert (N:~lin3ya4_cover7.KID_row_low k) by (intros (j & J & L);pose proof (lin3xw3_low.no_low13 k (k-7) j ltac:(lia) J);unfold row_low in L;lia).
 pose proof (gap9_8 k ltac:(lia) H) as G. unfold lin3ya4_cover8.KIDGAP8,lin3ya4_cover8.KIDROWS8 in G. tauto.
Qed.
(* THE REMOVAL THEOREMS *)
Theorem drop_carry_up k : 9<=k -> k mod 4=0 -> KID_carry_up k -> lin3ex1_levels.stepAt k \/ GAP_missL k \/ GAP_edge k \/ GAP_carry_high k \/ GAP_next k \/ KID_carry_next k \/ KID_low_root9 k.
Proof. intros K K4 _. destruct (child_step9 k K K4) as [H|H];[tauto|]. unfold KIDGAP9,KIDROWS9 in H. tauto. Qed.
Theorem drop_spent_high k : 9<=k -> k mod 4=0 -> GAP_spent_high k -> lin3ex1_levels.stepAt k \/ GAP_missL k \/ GAP_edge k \/ GAP_carry_high k \/ GAP_next k \/ KID_carry_next k \/ KID_low_root9 k.
Proof. intros K K4 _. destruct (child_step9 k K K4) as [H|H];[tauto|]. unfold KIDGAP9,KIDROWS9 in H. tauto. Qed.
Theorem gap8_drop k : 9<=k -> k mod 4=0 -> lin3ya4_cover8.KIDGAP8 k -> lin3ex1_levels.stepAt k \/ KIDGAP9 k.
Proof. intros K K4 _. exact (child_step9 k K K4). Qed.
Theorem gap9_false96 : ~KIDGAP9 96. Proof. intro G. exact (lin3ya4_cover8.gap8_false96 (gap9_8 96 ltac:(lia) G)). Qed.
Theorem gap9_false288 : ~KIDGAP9 288. Proof. intro G. exact (lin3ya4_cover8.gap8_false288 (gap9_8 288 ltac:(lia) G)). Qed.
