(* lin3yb7_step (stage lin3yb7), after lin3yb1_line15: EVERY LINE LEVEL STEPS.
   line_step : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k.   No gap, no level cap, no test.
   law_off   : an untied row that is not one date before its deadline (lin3yb7_line.lawD).   law_all : every untied row above row two; one date before the deadline by lin3yb7_w_yb9_line.near_root.
   offS      : the rows of the line from them (lin3yb7_w_yb1_lineN.offNN): the tied row above a carrying one is listed (lin3yb7_date.cut_above), so neither GAP_carry_low nor GAP_low_cut is asked.
   One kind of level, one step up: not by itself a statement that the machine never halts, and no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb7_w_yb1_edge5 lin3xw5_use lin3ex1_levels lin3yb1_date lin3yb1_own lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kindT lin3yb7_w_yb1_kindN lin3yb7_w_yb1_lineR lin3yb7_w_yb1_lineT lin3yb7_w_yb1_lineN lin3xy9_far lin3yb7_w_xy9_plug lin3yb7_w_xz0_deep lin3yb7_w_xz0_flag lin3yb7_w_xz7_high lin3yb7_w_yb9_line lin3yb7_line.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
From L3 Require Import lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation carryV := lin3yb7_w_xz0_deep.carryV.
Lemma law_off n b i : let k:=level n in let m:=rootM k in 9<=k -> i+5<=k -> lU k m i<lM k m i -> ~lin3yb7_w_xy9_plug.nearGap k m i -> lin3yb7_w_yb1_kindT.rowLawN n m b (carryV k m i) i.
Proof.
 intros k m K9 I Lt Nn. apply lin3yb7_w_yb1_kindT.law_front. apply lin3yb7_line.lawD;[exact K9|exact I| |exact Lt].
 intros [G|[(E & G & _)|G]];[exact (Nn G)| |exact (G (lin3yb7_w_xz7_high.top_root k K9))].
 subst i. pose proof (lin3xy9_far.two_far k K9). fold k m in G. unfold m in G. lia.
Qed.
Lemma near_none k : 9<=k -> ~lin3yb7_w_xy9_plug.nearGap k (rootM k) 0.
Proof. intros K9 (E & P). pose proof (lin3xy9_far.near_rows k 0 K9 ltac:(lia) E P) as (A & _). lia. Qed.
Theorem law_all n b j : let k:=level n in let m:=rootM k in 9<=k -> S j+5<=k -> lU k m (S j)<lM k m (S j) -> lin3yb7_w_yb1_kindN.rowLawW n m b (carryV k m (S j)) (S j).
Proof.
 intros k m K9 I Lt.
 assert (Dn:{lin3yb7_w_xy9_plug.nearGap k m (S j)}+{~lin3yb7_w_xy9_plug.nearGap k m (S j)}) by (unfold lin3yb7_w_xy9_plug.nearGap,lin3xy9_far.nearRow;apply dec_and;[apply Nat.eq_dec|apply Z_lt_dec]).
 destruct Dn as [(E & P)|Nn].
 - intros d W xs F Mo. destruct (lin3yb7_w_yb9_line.near_root n (S j) d W xs K9 I E P (lin3yb7_w_yb9_line.facts_deck n m (S j) d W xs _ F Mo)) as (v & S0 & nx & G).
   exists (lU k m (S j)),v,(Some S0),nx. exact (lin3yb7_w_yb1_kindN.near_law b _ _ _ _ _ _ _ _ _ E G).
 - exact (lin3yb7_w_yb1_kindN.law_weak n m b _ (S j) (law_off n b (S j) K9 I Lt Nn)).
Qed.
Theorem offS N : let k:=level N in 9<=k -> k mod 4=1 -> lin3yb7_w_yb1_lineT.rowsGood N.
Proof.
 intros k K9 K41. assert (Lt:lU k (rootM k) 0<lM k (rootM k) 0) by (pose proof (lin3xy9_far.two_far k K9);lia).
 apply (lin3yb7_w_yb1_lineN.offNN N (carryV k (rootM k)) K9 K41).
 - exact (lin3yb7_w_xz0_flag.flagV k (rootM k)).
 - exact (law_off N false 0 K9 ltac:(lia) Lt (near_none k K9)).
 - intros _. exact (law_off N true 0 K9 ltac:(lia) Lt (near_none k K9)).
 - intros j I L. exact (law_all N _ j K9 I L).
Qed.
(* THE LINE LEVEL *)
Theorem line_step k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k.
Proof.
 intros K9 K41. destruct (lin3yb7_w_yb1_lineT.line_levelT (fun _=>False) (fun N A B=>or_introl (offS N A B)) k K9 K41) as [S|(_ & [])]. exact S.
Qed.
Print Assumptions line_step.
