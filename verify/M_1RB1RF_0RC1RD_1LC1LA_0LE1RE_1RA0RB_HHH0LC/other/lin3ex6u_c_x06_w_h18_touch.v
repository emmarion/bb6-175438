From L3 Require lin3e0_fastphi lin3e306_descend lin3ex6u_c_x03_u_h18_call lin3ex6u_c_x06_base lin3h17_e546_gate lin3x03_pay lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e227_relay lin3e512_turn lin3e505_clock lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h16_e512_turn lin3h17_limit lin3h17_e512_turn lin3e41_tow lin3e20_zone lin3e34_tr lin3h13_zone.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e558_action lin3e540_cross lin3h15_e505_pay lin3h16_e507_seq lin3e42_fast lin3e255_tick lin3e525_tick lin3e257_gate lin3h15_e504_class lin3e258_forecast lin3e257_budget lin3e240_guard lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e281_clear lin3e280_gap lin3e537_cross lin3e306_gap lin3e299_loose.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
From L3 Require Import lin3h18_touch.
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma call_touch ka d G w v p g :
 let C:=Pnx (upperP ka) in let q:=PEof C in let x:=callAmount ka d G in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 7<=ka<=ka -> lin3x15_pay.anyDate ka d -> @lin3h17_e546_gate.rootLimit true ka (2*d+3) ->
 rich (upperP ka) G -> ordinary (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G) ->
 dP w=C -> loneAdmission w x -> lin3e306_gap.short_gap C v -> scales4 q p ->
 exists d0, dP d0=upperP ka /\
  lin3e540_cross.descend (upperP ka) [d0] [@lin3h15_e505_step.frame true ka (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G)]
    (balanceAt ka (17+8*(2*d+3)) (2+2*(2*d+3))) C x v /\
  testAtD (upperP ka) (balanceAt ka (17+8*(2*d+3)) (2+2*(2*d+3))) false (S p) g
   (@lin3h15_e505_step.line true ka (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G) [loose C v])
   true (finalSize q p) (Z.to_nat (rest4 q p D g))
   (@lin3h15_e505_step.line true ka (2*d+4) (startRow (S (S d)) (@refund true ka d)) (fresh (Z.to_nat (credit4 q p D B)))).
Proof.
 intros C q x D B K S0 H F O Hw Adm Sh Sc.
 destruct (@lin3ex6u_c_x03_u_h18_call.call_row true ka d G ltac:(lia) S0 (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia)) H F O) as (h & FR).
 set (d0:=root ka h h 3) in *. exists d0. split;[reflexivity|].
 pose proof (row_charged _ _ _ _ _ FR) as Ch.
 destruct FR as ((Bu & Fm & L) & J & Pay).
 rewrite (@lin3h16_e512_turn.last_shape true ka d G). cbn [lin3h15_e505_step.frame lin3h15_e505_step.line].
 rewrite <-(due_line ka (2*d+3)).
 set (r:=@lin3h15_e504_hist.due true ka (2*d+3)) in *.
 set (rs:=@lin3h15_e504_class.writes true ka (2*d+3) (S (S d))) in *.
 set (gg:=@lin3h16_e507_seq.fee true ka d) in *. set (gf:=@lin3h16_e512_turn.far true ka d G) in *.
 set (s:=(rs,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some gg,Some gf):lst).
 assert (T:forecast d0 r (brief s)=x).
 { unfold x,callAmount. fold gg gf. unfold s. cbn [brief].
   change (further (dP d0) (outR d0 r (length rs)) gg gf=further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) gg gf).
   rewrite <-L. change (dP d0) with (upperP ka).
   exact (f_equal (fun t=>further (upperP ka) t gg gf) (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia))). }
 assert (De:lin3e540_cross.descend (upperP ka) [d0] [s] r C x v).
 { refine (lin3e540_cross.through d0 [] [] r rs _ gg gf C x v Ch _).
   change (lin3e540_cross.descend C [] [] (forecast d0 r (brief s)) C x v). rewrite T.
   pose proof (lin3e540_cross.touch w x v ltac:(rewrite Hw;exact (regA_PL ka 2 ltac:(lia))) Adm ltac:(rewrite Hw;exact Sh)) as Tc.
   rewrite Hw in Tc. exact Tc. }
 split;[exact De|].
 pose proof (touchD (upperP ka) r [d0] [s] C x v p g De Sc) as Te.
 change (testAtD (upperP ka) r false (S p) g (lvOf (upperP ka) s::[loose C v]) true (finalSize q p) (Z.to_nat (rest4 q p D g))
   (lvOf (upperP ka) (empty_row d0 r s (coin d0 r s))::fresh (Z.to_nat (credit4 q p D B)))) in Te.
 replace (empty_row d0 r s (coin d0 r s)) with (afterCarry (upperP ka) r rs gg) in Te
   by (unfold s,afterCarry,empty_row,coin;change (lastPaid (upperP ka) r rs) with (lastPaid (dP d0) r rs);rewrite L;reflexivity).
 unfold afterCarry in Te. change (dP d0) with (upperP ka) in Te.
 unfold rs,r in Te. rewrite (@lin3h15_e504_update.drop_row true ka (2*d+3) (S (S d)) (upperP ka) ltac:(lia) ltac:(lia)) in Te.
 assert (Y:lastPaid (upperP ka) (@lin3h15_e504_hist.due true ka (2*d+3)) (@lin3h15_e504_class.writes true ka (2*d+3) (S (S d)))=
   @lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) by exact (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia)).
 rewrite Y in Te. replace (2*d+4) with (S (2*d+3)) by lia. exact Te.
Qed.
