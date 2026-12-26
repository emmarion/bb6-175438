From L3 Require lin3e0_fastphi lin3e223_place lin3e255_tick lin3e257_budget lin3e257_gate lin3e258_forecast lin3e280_gap lin3e281_clear lin3e34_tr lin3e41_tow lin3e512_turn lin3e525_tick lin3e8_arith lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h18_touch lin3h22_values lin3h24_row.
From L3 Require Import lin3e8_arith.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn lin3h15_e504_hist lin3h15_e504_update lin3e41_tow lin3e34_tr lin3e281_clear.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e525_tick lin3h15_e505_step lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3h18_touch lin3h24_row lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Definition rowTwoAfter ka (t:N) : lst :=
 let x3:=@lin3h22_values.amountAt true ka 3 in let x4:=@lin3h22_values.amountAt true ka 4 in
 ([x4; (4*x4-3*x3)%Z], (t-2)%N, None, None).
Lemma newL_two P r a b : newL P r [a;b]=[r;(4*r-3*a)%Z;(4*(4*r-3*a)-3*b)%Z].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal;[lia|]. f_equal. lia. Qed.
Lemma exit_root ka d Q D' G h ds' ss z :
 let d0:=lin3e255_tick.root ka h h 3 in let r:=@lin3h15_e504_hist.due true ka Q in
 let s:=@frame true ka Q (@lin3h16_e512_turn.lastRow true ka d G) in
 Q=2*d+3 -> D'=S (S d) -> 6<=ka -> carries d0 ds' s ss r ->
 lin3e258_forecast.forecast d0 r (lin3e257_budget.brief s)=callAmount ka d G /\
 lin3e34_tr.lvOf (dP d0) (lin3e281_clear.empty_row d0 r s (lin3e280_gap.coin d0 r s))::z=
 @lin3h15_e505_step.line true ka (S Q) (startRow D' (@lin3h17_e512_turn.refund true ka d)) z.
Proof.
 intros d0 r s -> -> K Ca. unfold s in *. clear s. unfold r in *. clear r.
 rewrite (@lin3h16_e512_turn.last_shape true ka d G) in *. cbn [lin3h15_e505_step.frame] in *.
 set (r:=@lin3h15_e504_hist.due true ka (2*d+3)) in *.
 set (rs:=@lin3h15_e504_class.writes true ka (2*d+3) (S (S d))) in *.
 set (gg:=@lin3h16_e507_seq.fee true ka d) in *. set (gf:=@lin3h16_e512_turn.far true ka d G) in *.
 set (s:=(rs,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some gg,Some gf):lst).
 assert (L:lastPaid (dP d0) r rs=lin3e257_gate.outR d0 r (length rs))
   by (destruct ds';cbn [carries] in Ca;destruct Ca as (_ & ((_ & _ & L) & _) & _);exact L).
 clear Ca.
 assert (Y:lastPaid (upperP ka) r rs=@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d)))
   by exact (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia)).
 split.
 - unfold callAmount. fold gg gf. unfold s. cbn [lin3e257_budget.brief].
   change (further (dP d0) (lin3e257_gate.outR d0 r (length rs)) gg gf=further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) gg gf).
   rewrite <-L. change (dP d0) with (upperP ka). rewrite Y. reflexivity.
 - change (dP d0) with (upperP ka).
   replace (lin3e281_clear.empty_row d0 r s (lin3e280_gap.coin d0 r s)) with (afterCarry (upperP ka) r rs gg)
     by (unfold s,afterCarry,lin3e281_clear.empty_row,lin3e280_gap.coin;change (lastPaid (upperP ka) r rs) with (lastPaid (dP d0) r rs);rewrite L;reflexivity).
   unfold afterCarry. unfold rs,r.
   rewrite (@lin3h15_e504_update.drop_row true ka (2*d+3) (S (S d)) (upperP ka) ltac:(lia) ltac:(lia)).
   fold rs r. rewrite Y. reflexivity.
Qed.
