(* lin3yb7_w_xz7_flag (stage lin3xz7): THE LINE'S ROW LAWS TOGETHER, in the form lin3yb7_w_yb1_lineF.offF asks, flag lin3yb7_w_xz0_deep.carryV.
   rowGapW k m i : what is left: the row one short of its deadline (lin3yb7_w_xy9_plug.nearGap, twoNear), a flagged row under a tied one (carry_tied), a last call m whose top row is not at date 49 (not topAt; empty at m = rootM k).
   lawW  : off rowGapW EVERY row that is not tied has its law, visited once more too, and NO goneAt is asked: rowRest is gone but for the near row.
   rowGapX = rowGapW or belowGone:   lawX, flagX, tiedX, goneX : LawF, FlagF, TiedF, GoneF of offF as it stands.   With lawW a join needs neither GoneF nor GAP_two_gone9.
   gapW_line : at m = rootM k, k >= 9 : lin3xy9_far.nearAt or carry_tied only.   No level theorem, no cap, no width. *)
From Coq Require Import Arith ZArith Bool Lia.
From L3 Require Import lin3e221_loop.
From L3 Require lin3yb7_w_xz7_high lin3yb7_w_xz7_band lin3yb7_w_xy9_plug lin3xy9_far lin3yb7_w_xy9_edge lin3yb7_w_xy2_kind lin3yb1_kind lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_ckind lin3yb1_date lin3yb1_own lin3e227_upper lin3e9_unit lin3yb7_w_xz0_deep lin3yb7_w_xz0_top.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation row_miss := lin3yb1_kind.row_miss.
Local Notation carryV := lin3yb7_w_xz0_deep.carryV.
Local Notation carry_tied := lin3yb7_w_yb1_ckind.carry_tied.
Local Notation goneAt := lin3yb7_w_yb1_kind9.goneAt.
Local Notation rowLaw := lin3yb7_w_yb1_kindA.rowLaw.
Local Notation nearGap := lin3yb7_w_xy9_plug.nearGap.
Local Notation twoNear := lin3yb7_w_xy9_plug.twoNear.
Definition rowGapW (k m i:nat) : Prop := nearGap k m i \/ twoNear k m i \/ carry_tied k m i \/ ~lin3yb7_w_xz7_high.topAt k m.
Definition rowGapX (k m i:nat) : Prop := rowGapW k m i \/ lin3yb7_w_xy9_plug.belowGone k m i.
Lemma miss_far k m i : row_miss k m i -> ~nearGap k m i -> ~twoNear k m i -> lin3yb7_w_xz7_high.farRow k m i.
Proof.
 intros (Lt & _ & Un) N1 N2. unfold lin3yb7_w_xy9_plug.nearGap,lin3xy9_far.nearRow in N1. unfold lin3yb7_w_xy9_plug.twoNear in N2.
 assert (A:lU k m i+2<=lM k m i) by (destruct (Nat.eq_dec (S (lU k m i)) (lM k m i)) as [E|E];[exfalso;exact (N1 (conj E Un))|lia]).
 split;[exact A|]. intro I0. destruct (le_lt_dec (lM k m i) (lU k m i+2)) as [L|L];[exfalso;exact (N2 (conj I0 (conj (conj Lt L) Un)))|exact L].
Qed.
Lemma miss_flag k m i : row_miss k m i -> carryV k m i=false.
Proof. intros (_ & Ov & _). destruct (carryV k m i) eqn:C;[exfalso|reflexivity]. destruct (proj1 (lin3yb7_w_xz0_top.carryV_row k m i C)) as (_ & Cap & _). lia. Qed.
Lemma miss_dec k m i : {row_miss k m i}+{~row_miss k m i}.
Proof.
 unfold lin3yb1_kind.row_miss. destruct (lt_dec (lU k m i) (lM k m i)) as [A|A];[|right;tauto]. destruct (Z_lt_dec (lin3e9_unit.AP (lSz k i)) (lP k i (lU k m i))) as [B|B];[|right;tauto].
 destruct (Z_lt_dec (lP k i (lU k m i)) (lin3e227_upper.tollL (lSz k i))) as [C|C];[left;tauto|right;tauto].
Qed.
Theorem lawW n m b i : 9<=level n -> i+5<=level n -> ~rowGapW (level n) m i -> lU (level n) m i<lM (level n) m i -> rowLaw n m b (carryV (level n) m i) i.
Proof.
 intros K I NG Lt. unfold rowGapW in NG. assert (Tp:lin3yb7_w_xz7_high.topAt (level n) m) by (unfold lin3yb7_w_xz7_high.topAt in *;lia).
 assert (OldW:((row_miss (level n) m i -> lU (level n) m i mod 2=0 -> False) /\ (row_miss (level n) m i -> (100*lP (level n) i (lU (level n) m i)<867*4^Z.of_nat (lSz (level n) i))%Z)) -> rowLaw n m b (carryV (level n) m i) i).
 { intros (Od & Lo). assert (Gn:~goneAt (level n) m i) by (intros (Ms & Ev & _);exact (Od Ms Ev)).
   apply lin3yb7_w_xy9_plug.lawY;[exact K|exact I| |intros _;exact Gn|exact Lt]. intros [(Ms & [H|(Ev & _)])|[(_ & G)|[G|[G|G]]]].
   - specialize (Lo Ms). pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz (level n) i)) ltac:(lia)). lia.
   - exact (Od Ms Ev).
   - exact (Gn G).
   - apply NG. left. exact G.
   - apply NG. right. left. exact G.
   - apply NG. do 2 right. left. exact G. }
 destruct (miss_dec (level n) m i) as [Ms|Nm];[|apply OldW;split;intro Ms;[intros _|exfalso];exact (Nm Ms)].
 assert (Fr:lin3yb7_w_xz7_high.farRow (level n) m i) by (apply miss_far;[exact Ms|tauto|tauto]).
 destruct (Z_lt_ge_dec (100*lP (level n) i (lU (level n) m i)) (867*4^Z.of_nat (lSz (level n) i))) as [Lo|Hi].
 - destruct (Nat.eq_dec (lU (level n) m i mod 2) 0) as [Ev|Od];[|apply OldW;split;[intros _ Ev;exact (Od Ev)|intros _;exact Lo]].
   rewrite (miss_flag _ _ _ Ms). exact (lin3yb7_w_xz7_band.band_law n m b i I Tp Fr Ms Ev Lo).
 - rewrite (miss_flag _ _ _ Ms). exact (lin3yb7_w_xz7_high.high_law n m b i I Tp Fr Ms (Z.ge_le _ _ Hi)).
Qed.
Theorem lawX n m b i : 9<=level n -> i+5<=level n -> ~rowGapX (level n) m i -> (b=true -> ~goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> rowLaw n m b (carryV (level n) m i) i.
Proof. intros K I NG _ Lt. apply lawW;[exact K|exact I| |exact Lt]. intro G. apply NG. left. exact G. Qed.
Theorem flagX k m i : carryV k m i=true -> lin3yb1_kind.row_carry k m i. Proof. exact (lin3yb7_w_xy9_plug.flagY k m i). Qed.
Theorem tiedW k m i : carryV k m i=true -> lU k m (S i)=lM k m (S i) -> rowGapW k m i.
Proof. intros C E. do 2 right. left. exact (conj (flagX k m i C) E). Qed.
Theorem tiedX k m i : carryV k m i=true -> lU k m (S i)=lM k m (S i) -> rowGapX k m i.
Proof. intros C E. left. exact (tiedW k m i C E). Qed.
Theorem goneX k m i : carryV k m i=true -> goneAt k m (S i) -> rowGapX k m (S i).
Proof.
 intros C G. right. split;[|exact G]. exists i. split;[reflexivity|]. apply lin3yb7_w_xz0_deep.carryV_L in C. unfold lin3yb7_w_xy2_kind.carryL in C. apply andb_prop in C as [C _]. exact C.
Qed.
Theorem gapW_line k i : 9<=k -> i+5<=k -> rowGapW k (lin3yb1_own.rootM k) i -> lin3xy9_far.nearAt k (lin3yb1_own.rootM k) i \/ carry_tied k (lin3yb1_own.rootM k) i.
Proof.
 intros K I [(G & Un)|[(G0 & G & Un)|[G|G]]].
 - left. destruct (lin3xy9_far.near_rows k i K I G Un) as (A & B). exact (conj A (conj B (conj (conj G Un) (lin3xy9_far.near_bound k i K I G Un)))).
 - exfalso. subst i. pose proof (lin3xy9_far.two_far k K). lia.
 - right. exact G.
 - exfalso. exact (G (lin3yb7_w_xz7_high.top_root k K)).
Qed.
