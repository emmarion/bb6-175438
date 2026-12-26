From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e216_room lin3e218_space lin3e221_start lin3e227_first lin3e227_five lin3e227_relay lin3e228_loop lin3e228_two lin3e229_test lin3e229_window lin3e230_fire lin3e234_over lin3e234_paid lin3e234_scale lin3e235_five lin3e235_resume lin3e236_back lin3e236_deposit lin3e236_five lin3e236_fresh lin3e236_push lin3e236_turns lin3e237_affine lin3e237_amount lin3e237_five lin3e237_next lin3e238_blank lin3e238_cross lin3e238_guard lin3e238_merge lin3e239_bound lin3e239_point lin3e239_restart lin3e248_resume lin3e328_opening lin3e329_early lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e248_resume.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e228_loop lin3e228_two lin3e230_fire lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_back lin3e236_push lin3e216_room lin3e229_test lin3e93_sweep lin3e221_start lin3e202_blank lin3e227_first lin3e227_five lin3e229_window lin3e234_paid lin3e234_scale lin3e234_over lin3e235_resume lin3e235_five lin3e236_five lin3e202_five lin3e218_space lin3e239_restart lin3e237_five lin3e237_next lin3e237_amount lin3e237_affine lin3e238_guard lin3e238_merge lin3e238_blank lin3e238_cross lin3e239_bound lin3e239_point lin3e328_opening lin3e329_early.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 Loop lin3e228_free.Aligned balanceAt passesU third.
Local Opaque even3 keep3 depositSize issued triple stored3 lin3e236_push.after3 freshL.
Local Opaque ready4 twoTurns lin3e229_facts.fits lin3e229_facts.highLast placedL.
Local Opaque at4 allows3 budget3 synced balance3 even4.
Local Opaque stopped4.
Section Bottom.
Variables (src:Q*tape) (L:side).
Hypothesis Inlet : open_at 1 (N.to_nat rear) lin3e202_blank.beyond src L.
Theorem with_interval64 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists rs a g Rt dst, List.length rs=2 /\
 (Z.of_N a<=4*p4 (even3 1))%Z /\ (p4 (even3 1)<=4*Z.of_N (a-2))%Z /\
 ((8*p4 z<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ keep3 1 g lin3e202_blank.beyond=den Rt 0inf /\
 Loop 1 count5 32 49 10 L Rt (freshL rs (N.to_nat a)) dst /\ src -[L3]->+ dst.
Proof.
 intros Zlo Zhi.
 destruct ((with_interval40 src L Inlet) z Zlo Zhi) as (y & b & R & c40 & Res & (Bound & Cap) & A & P).
 destruct (guards56 _ _ _ _ _ Res A) as (Pass & Short).
 destruct (paid_five _ _ _ _ _ Res A) as (c & U & F & S0a & W).
 assert (Old:(16*p4 (even3 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ Zlo). clear - H Bound. lia. }
 destruct (swept_down 1 count5 28 41 8 L _ y b lin3e202_blank.beyond c Old S0a) as (v & Run & O).
 destruct (interval_resume z 1 count5 28 41 8 L _ y b lin3e202_blank.beyond v 2 3 Zlo Bound
   ltac:(change (7<=56);lia) eq_refl room64 window56 U F finite_end Pass Short O)
   as (a & g & Rt & Top & Ba & (G & Smaller) & E & Len & _ & mid & dst & w & Inv & X & T & Z0).
 destruct (after_two 5 25 4 (placedL 5 17 2 y) I) as (_ & _ & _ & H & _).
 rewrite as_fresh in Len,Z0.
 eexists. exists a,g,Rt,dst. split;[exact (eq_trans Len H)|].
 split;[exact Top|]. split;[exact Ba|]. split;[exact (conj G (Nat.le_trans _ _ _ Smaller Cap))|]. split;[exact E|]. split;[exact Z0|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ W
   (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ X T)))).
Qed.
Theorem with_interval120 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists rs a g Rt b h dst,
 let rs':=lin3e236_push.after3 5 49 10 rs (N.to_nat a) in let y:=N.to_nat b in
 let r:=budget3 5 (last rs 0%Z) in
 List.length rs=2 /\ List.length rs'=4 /\
 ((8*p4 z<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ keep3 1 g lin3e202_blank.beyond=den Rt 0inf /\
 (p4 (third 5)<=2*Z.of_N (b-2))%Z /\ (p4 (depositSize 1)<=3*Z.of_nat h)%Z /\
 (2*Z.of_nat h<=p4 (even4 5))%Z /\
 ready4 5 49 10 rs (N.to_nat a) /\
 synced 5 (last rs' 0%Z) (Z.of_nat (y-2)) /\ allows3 5 r /\
 ready4 5 81 18 rs' y /\
 passesU 5 3 (balanceAt 5 105 24) (triple 5 81 18 rs' y) /\
 at4 5 count5 48 81 18 L Rt rs' y h r dst /\ src -[L3]->+ dst.
Proof.
 intros Zlo Zhi.
 destruct (with_interval64 z Zlo Zhi) as (rs & a & g & Rt & c & Len & Top & B & G & E & H & P).
 destruct (deposit_scale 1) as (D & A & _).
 destruct (push_third 1 count5 32 49 10 L Rt rs (N.to_nat a) c 2 3 (depositSize 1)
   A D (deposit_price _ _ B) four_lifts room96 window64 (le_n _) ltac:(rewrite Len;lia) H)
   as (X & b & h & d & U & V & R & O & Q & J).
 pose proof (space64 rs a b h Top R O) as Y.
 assert (Len2:List.length (lin3e236_push.after3 5 49 10 rs (N.to_nat a))=4)
   by exact (eq_trans X (f_equal S (f_equal S Len))).
 destruct (next_meet 1 count5 32 49 10 L Rt rs (N.to_nat a) b h d 2 3
   ltac:(intro W;rewrite W in Len;discriminate) R O U four_lifts room120 window96 (le_n _)
   X ltac:(change (S (S (List.length (lin3e236_push.after3 5 49 10 rs (N.to_nat a))))<=34);rewrite Len2;lia) J)
   as (_ & Sync & Eq & _ & Ready & Pass & e & T & Linked).
 pose proof (guard64 rs _ Len R) as F.
 destruct (linked_merge 5 count5 48 81 18 L Rt _ _ h _ e ltac:(clear;lia)
   (enough3 _ _ V) F Eq Linked) as (dst & Z0 & C).
 exists rs,a. exists g,Rt,b,h,dst. cbv zeta.
 split;[exact Len|]. split;[exact Len2|]. split;[exact G|]. split;[exact E|].
 split;[exact U|]. split;[exact V|]. split;[exact Y|]. split;[exact R|]. split;[exact Sync|].
 split;[exact F|]. split;[exact Ready|]. split;[exact Pass|]. split;[exact C|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ T Z0))).
Qed.
Theorem with_interval_contact z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists rs a g b h dst,
 let rs':=lin3e236_push.after3 5 49 10 rs (N.to_nat a) in let y:=N.to_nat b in
 let r:=budget3 5 (last rs 0%Z) in
 List.length rs=2 /\ List.length rs'=4 /\
 ((8*p4 z<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\
 (p4 (third 5)<=2*Z.of_N (b-2))%Z /\ (p4 (depositSize 1)<=3*Z.of_nat h)%Z /\
 (2*Z.of_nat h<=p4 (even4 5))%Z /\
 ready4 5 49 10 rs (N.to_nat a) /\
 synced 5 (last rs' 0%Z) (Z.of_nat (y-2)) /\ allows3 5 r /\
 ready4 5 81 18 rs' y /\
 passesU 5 3 (balanceAt 5 105 24) (triple 5 81 18 rs' y) /\
 stopped4 5 count5 48 81 18 L rs' y h r (keep3 1 g lin3e202_blank.beyond) dst /\ src -[L3]->+ dst.
Proof.
 intros Zlo Zhi. destruct (with_interval120 z Zlo Zhi) as (rs & a & g & Rt & b & h & c & Len & X & G & E & B & V &
   U & H & Sync & F & Ready & Pass & M & P).
 pose proof (enough3 _ _ V) as J.
 destruct (stop4 5 count5 48 81 18 L Rt _ _ h _ c _ ltac:(clear;lia)
   F ltac:(clear - J;lia) U E M) as (dst & T & A).
 exists rs,a. exists g,b,h,dst. cbv zeta.
 split;[exact Len|]. split;[exact X|]. split;[exact G|].
 split;[exact B|]. split;[exact V|]. split;[exact U|]. split;[exact H|]. split;[exact Sync|].
 exact (conj F (conj Ready (conj Pass (conj A (progress_evstep_trans _ _ _ _ P T))))).
Qed.
End Bottom.
