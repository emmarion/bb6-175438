From BusyCoq Require TM.
From L3 Require lin3h15_e504_class lin3h16_e507_seq.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3e227_relay lin3h05_origin lin3h09_side lin3h12_route lin3e582_path lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e281_clear lin3h09_down lin3h11_token.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e255_tick lin3e525_tick lin3h13_zone lin3h13_start lin3h13_price lin3h15_e505_step lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3e558_action lin3e279_rows lin3e233_mark lin3e233_train lin3e560_gap lin3h22_values lin3h24_row lin3h24_nine.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Theorem exit_far n Fb tail Q d ds row ss p b c :
 let ka:=level n in let r:=balanceAt ka (17+8*Q) (2+2*Q) in
 let j:=child_size (d::ds) in let s1:=3+z3 j p in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 dP d=upperP ka -> carries d ds row ss r -> scales3 j p -> (32*p4 s1<=Z.of_nat b)%Z ->
 irrFar n Fb true (S (S p)) b tail Q (zoneT (d::ds) (row::ss) []) c ->
 exists dst, c -[tm]->* dst /\
  irrFar n Fb false s1 (gapT (d::ds) (row::ss) r p b) tail (S Q)
    (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N (tokT (d::ds) (row::ss) r p))) []) dst /\
  gapT (d::ds) (row::ss) r p b<=b /\ (Z.of_nat b-16*p4 s1<=Z.of_nat (gapT (d::ds) (row::ss) r p b))%Z /\
  strongPrice (S (z3 j p)) (Z.to_nat (tokT (d::ds) (row::ss) r p)).
Proof.
 intros ka r j s1 Young Room E Ca Sc Pay Far.
 pose proof (carries_stops _ _ _ _ _ Ca) as St.
 pose proof (stopD (upperP ka) r d ds row ss p b E St Sc) as T. cbv zeta in T. fold j in T. fold s1 in T.
 assert (L:S (S p)<s1) by (unfold s1,z3;lia).
 destruct (stepY n Fb tail Q true (S (S p)) b _ false s1 _ _ c (conj Young Room) (test_route _ _ _ _ _ _ _ _ _ _ T) (fun _=>Pay) Far)
   as (dst & Run & Far2 & Gp).
 destruct (Gp L) as [Le Lo].
 pose proof (paidG_eq p) as Pd. assert (Mo:=four_le p s1 ltac:(clear - L;lia)). pose proof (four_pos s1) as Po.
 assert (Paid:paidG p<=b) by (clear - Pd Mo Po Pay;lia).
 assert (High:(16*p4 (3+z3 j p)<=Z.of_nat b)%Z) by (fold s1;clear - Po Pay;lia).
 pose proof (exit_priced n Fb Q d ds row ss c p b tail E Sc Paid High Young Room (previous_short _ _ _ _ _ St) Far) as Pr.
 cbv zeta in Pr. fold ka r j in Pr.
 exists dst. split;[exact Run|]. split;[exact Far2|]. split;[exact Le|]. split;[exact Lo|exact (proj1 Pr)].
Qed.
Lemma amount_four ka : @amountAt true ka 4=
 lin3e525_tick.further (upperP ka) (@lin3h15_e505_pay.exitPay true ka 27 14) (@lin3h16_e507_seq.fee true ka 12)
   (@lin3h16_e512_turn.far true ka 12 (@lin3h17_e512_turn.refund true ka 10)).
Proof. unfold amountAt. reflexivity. Qed.
Lemma both_carry ka (tok:nat) e h G :
 6<=ka -> dP e=Pnx (upperP ka) ->
 fullRow (root ka h h 3) (@lin3h15_e504_hist.due true ka 27) (@lin3h15_e504_class.writes true ka 27 14) (@lin3h16_e507_seq.fee true ka 12) (@lin3h16_e512_turn.far true ka 12 G) ->
 G=@lin3h17_e512_turn.refund true ka 10 ->
 carries e [] (rowTwoState ka tok) [] (@amountAt true ka 4) ->
 carries (root ka h h 3) [e] (@frame true ka 27 (@lin3h16_e512_turn.lastRow true ka 12 G)) [rowTwoState ka tok] (@lin3h15_e504_hist.due true ka 27).
Proof.
 intros K E F EG C2. rewrite (@lin3h16_e512_turn.last_shape true). cbn [frame carries].
 split;[reflexivity|]. split;[exact F|]. split;[exact E|].
 change (dP (root ka h h 3)) with (upperP ka). unfold lin3e525_tick.lastPaid.
 rewrite (@last_out true ka 27 14 K ltac:(lia)). subst G. rewrite amount_four in C2. exact C2.
Qed.
