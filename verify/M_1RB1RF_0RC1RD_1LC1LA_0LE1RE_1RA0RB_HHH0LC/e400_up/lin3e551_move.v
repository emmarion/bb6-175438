From L3 Require lin3e223_place lin3e281_clear lin3e299_loose lin3e41_tow lin3e526_stop lin3e529_join lin3e539_unwind lin3e540_cross lin3e540_touch lin3e540_visit lin3e541_phase lin3e542_clock lin3e542_height lin3e544_head lin3e544_restore lin3e551_read lin3e551_stamp.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e544_head lin3e544_restore lin3e540_visit lin3e540_touch lin3e540_cross lin3e542_clock lin3e541_phase lin3e526_stop lin3e529_join lin3e539_unwind lin3e281_clear lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e299_loose lin3e551_stamp lin3e542_height.
Local Open Scope nat_scope.
Lemma last_short ka Q f row ss p d :
 dP f=upperP ka -> stops f [] row ss (atDate ka Q) ->
 phaseAt ka Q true p (zoneT [f] (row::ss) []) d ->
 heightFits true p (atDepth (upperP ka) 1) -> Q=3.
Proof.
 intros E H (_ & F & U) W. pose proof (unique_size _ _ _ _ _ F W) as B. subst d.
 pose proof (proj2 (stop_size _ _ _ _ _ H)) as V.
 change (S (phaseSum (zoneT [f] (row::ss) []))=4) in V.
 change (Q+4=4+phaseSum (zoneT [f] (row::ss) [])) in U. lia.
Qed.
Lemma sent_contact ka Q P ds ss C x v y :
 6<=ka -> P=upperP ka -> descend P ds ss (atDate ka Q) C x v ->
 rootShape ka Q (zoneT ds ss [loose C v]) ->
 sent ka Q (zoneT ds ss [loose C v]) (refill ds ss (atDate ka Q) y).
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [w x v G B T|w ds ss r rs G g gf C x v s H A];subst.
 - cbn [zoneT]. rewrite E. intro J. exact (False_rect _ (root_lone _ _ _ J)).
 - intro I. exact (sent_charged ka Q w rs G g gf _ _ K E H I).
Qed.
Theorem sent_visit ka Q a p z b e w d :
 6<=ka -> 4<=Q -> visit ka Q a p z b e w ->
 rootShape ka Q z -> phaseAt ka Q a p z d -> sent ka Q z w.
Proof.
 intros K B V. destruct V as [db p z w A|f ds row ss p r a b j e D Stop Scale|
   ds ss C x v p r Scan Space].
 - intros I _. exact (sent_rise _ _ _ _ _ K eq_refl A I).
 - intros I H. destruct ds as [|h ds].
   + pose proof (proj1 (stop_size _ _ _ _ _ Stop)) as X. rewrite D in X.
     fold a j in X. rewrite X in Scale.
     pose proof (last_short ka Q f row ss p d D Stop H Scale). lia.
   + destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
     unfold newRows,a,b. cbn [cleared zoneT].
     exact (sent_charged ka Q f rs G g gf _ _ K D (proj1 Stop) I).
 - intros I _. exact (sent_contact ka Q _ ds ss C x v _ K eq_refl Scan I).
Qed.
