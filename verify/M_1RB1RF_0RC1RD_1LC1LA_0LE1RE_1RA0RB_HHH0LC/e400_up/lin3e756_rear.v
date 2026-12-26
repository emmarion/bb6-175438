From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e136_foldv lin3e221_loop lin3e584_plan lin3e608_fold lin3e626_kind lin3e681_scale lin3e683_fold lin3e683_rank lin3e684_advance lin3e684_sweep lin3e721_fund lin3e739_loose lin3e740_finish lin3e740_test lin3e740_train lin3e741_finish lin3e741_train lin3e93_sweep lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e584_plan lin3e221_loop lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv altitude p4 lin3e605_dispatch.inRange lin3e643_bridge.at_frame.
From L3 Require Import lin3e136_foldv lin3e608_fold lin3e626_kind lin3e681_scale lin3e683_fold lin3e683_rank lin3e684_sweep lin3e684_advance lin3e721_fund lin3e739_loose lin3e740_train lin3e740_test lin3e740_finish lin3e741_train lin3e741_finish lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque suffix trainRoom endSize bareEnd afterSweep leafAt.
Inductive SweepReady (n:nat) (c:Q*tape) : bool -> nat -> Prop :=
| readyTrain z P q p b R :
  let k:=level (S n) in let u:=endSize q p in
  8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=q ->
  trainRoom P q p -> paidEnd (S n) u -> suffix DeathTrain p=den R 0inf ->
  atRear (S n) 16 P q b R c -> SweepReady n c false u
| readyWord P q p b R :
  let u:=bareEnd q p in
  3<=S n -> trainRoom P q p -> paidEnd (S n) u -> funded (S n) true u ->
  suffix PlainB p=den R 0inf -> atRear (S n) 16 P q b R c -> SweepReady n c true u
| readyFold xs s W G a y t u I :
  8<=level n -> leafAt (level n)<=rank s+countItems xs ->
  c=counted (S n) s W G a (itemsV xs) -> Rep s W G ->
  vsweepV s xs=Some y -> endTests (S n) (mass s W G a (ilenV xs)) I u t y ->
  SweepReady n c t u.
Theorem finish_ready n c t u :
 c0 -[tm]->+ c -> SweepReady n c t u ->
 exists dst T I,c -[tm]->+ dst /\ afterSweep (S n) t u T I dst.
Proof.
 intros H R. destruct R as [z P q p b R k u K Z B L M A E V
  |P q p b R u K M A F E V|xs s W G a y t u I K B E D V X].
 - exact (finish_markers (S n) z P q p b R c K Z B L M A H E V).
 - exact (finish_B (S n) P q p b R c K M A F H E V).
 - destruct (deep_fold n xs s W G a y t u I K B D V X) as [Long Gate].
   subst c. destruct (next_restored (S n) _ _ _ _ _ ltac:(unfold level in *;lia) H Long Gate)
     as (dst & Step & End).
   exists dst,(mass s W G a (ilenV xs)),I. exact (conj Step End).
Qed.
