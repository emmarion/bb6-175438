From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e261_birth lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e42_fast lin3e288_lifts lin3e288_class lin3e288_group lin3e287_level lin3e288_table lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e298_next lin3e20_zone lin3e227_upper lin3e299_loose lin3e281_clear lin3e290_sizes lin3e303_exact lin3e300_group lin3e295_lift lin3e289_level lin3e296_ready lin3e294_result lin3e292_choose lin3e293_walk lin3e303_order lin3e304_criterion lin3e305_after lin3e305_link lin3e306_gap lin3e306_arrival.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem train_horizon depth J m n irr l Rt v x u y a j w A b Q top c look i span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=lin3e294_result.finish (D (S m)) tokenIn z span in
 let t:=cycle_length m in let T:=16*b+t in let start:=empty_top z (snd answer) in
 let next:=delayed A b m 1 in let last:=D (S m) in
 let feed0:=currentR ka A T in let token:=terminal_input (S m) D next T feed0 in
 let offer:=new_offer last token start in let post:=new_top last token start in
 3<=depth -> i<turns depth -> ready_at m n irr l Rt v x u y a j w A b Q top c look i span ->
 0<J -> long_enough A b m J look -> regular last -> lin3e288_lifts.gates last ->
 short_gap (Pnx (dP last)) offer /\ encounter (Pnx (dP last)) offer /\
 2*pairsAt A (T+J*t)<=N /\
 2*pairsAt A T=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R mid h, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 c -[tm]->+ mid /\ DatedInv n N l R (shelf d f p m) A next T start mid /\
 loaded last start /\ J<=h /\
 (forall periods,0<periods ->
   (periods_fit ka A b m feed0 periods <-> periods<=h) /\
   (sized (S m) D next T feed0 (periods*t) <-> periods<=h)) /\
 2*pairsAt A (T+t)=2*pairsAt A Q+8*(i+1)+2^cycle_depth m /\
 loaded last post /\ (4100<=offer-tollL (Pnx (dP last)))%Z /\
 (forall e,dP e=Pnx (dP last) -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, mid -[tm]->+ dst /\ c -[tm]->+ dst /\
 DatedInv n N l (runsZ (Pnx (dP last)) [loose (Pnx (dP last)) offer] R)
    (shelf d f p m) A next (T+t) post dst.
Proof.
 intros ka N d f p D mode r q z tokenIn answer t T start next last feed0 tok offer post
    K I0 Entry Pos L Reg Gates.
 pose proof (paid_horizon depth J m n irr l Rt v x u y a j w A b Q top c look i span
    K I0 Entry Pos L Reg Gates) as Result.
 assert (S0:RegA (Pnx (dP last))).
 { pose proof (proj1 (numeric_table ka v x u y a j w (S m))) as Eq.
   fold D last in Eq. rewrite Eq. exact (regA_PL ka (S (S (S m))) ltac:(unfold ka,level;lia)). }
 assert (Gap:short_gap (Pnx (dP last)) offer).
 { destruct Result as (_ & _ & _ & R & mid & h & _ & _ & H & Load & HJ & Cut & _ & _ & Toll & _).
   destruct Entry as (_ & Date & _ & U & B & _ & _ & W & Cost & _ & _ & Pay & Test & Sep & _).
   rewrite Date in Cost.
   pose proof (next_exception n irr l R v x u y a j w A b m z tokenIn span mid
     Pay Test Sep Cost H) as Exc.
   destruct (after_window n irr A b m Q look i J ltac:(unfold level;lia) B Date W Pos L)
      as (_ & _ & _ & _ & Win).
   assert (G:uniform (S (S m)) D).
   { intros j0 P. destruct (Nat.eq_dec j0 (S m)) as [->|Ne].
     - exact (conj Reg Gates).
     - exact (U j0 ltac:(lia)). }
   pose proof (proj2 (proj1 (Cut 1 ltac:(lia))) (Nat.le_trans _ _ _ Pos HJ)) as One.
   pose proof (proj1 (one_period n irr l R v x u y a j w A b m start mid Cost H) One) as Fits.
   destruct (scalar_order n irr l R v x u y a j w A b m start mid (look-t)
     B G Win Cost H Fits Load) as (_ & Prices & _).
   destruct (proj2 (proj2 Exc) Prices) as (_ & Limits & _).
   exact (saved_gap _ span _ S0 Sep Toll (proj2 Limits)). }
 exact (conj Gap (conj (on_arrival _ _ S0 Gap) Result)).
Qed.
