From L3 Require lin3e20_zone lin3e34_tr lin3e41_tow lin3e525_tick.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Inductive observed (P:nat) (r:Z) : list lev -> list lev -> Prop :=
| growing G a :
   observed P r [] [([G],Some a,None)]
| adding f rs G b t F g c u :
   dP f=P -> budgeted f r rs ->
   observed P r (lvOf P (rs,G,None,b)::t)
     (lvOf P (newL P r rs,F,Some g,c)::u)
| keeping f rs G g b t F c u :
   dP f=P -> budgeted f r rs ->
   observed P r (lvOf P (rs,G,Some g,b)::t)
     (lvOf P (removelast (newL P r rs),F,None,c)::u).
Lemma see_rise P r z w : Rise P r z w -> observed P r z w.
Proof.
 intro A. destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|
    f r rs g gf t u H F T L A].
 - constructor.
 - eapply adding;[reflexivity|exact H].
 - eapply keeping;[reflexivity|exact H].
 - eapply keeping;[reflexivity|exact H].
Qed.
