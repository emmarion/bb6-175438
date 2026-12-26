From L3 Require lin3e11_inv lin3e257_budget lin3e257_div lin3e257_gate lin3e257_link lin3e38_up lin3e41_tow lin3e8_arith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e8_arith lin3e38_up lin3e257_div lin3e257_gate lin3e257_budget lin3e257_link.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e255_tick.tick token lin3e9_unit.KR outR bill lin3e34_tr.B0of enough.
Lemma reset_fields d r rs G g gf x :
 x=outR d r (length rs) ->
 brief (returnedD d r rs (token (dP d) x g)) =
 localNext d r (brief (rs,G,Some g,Some gf)).
Proof.
 intros ->. unfold returnedD,newLv. cbn [brief localNext].
 rewrite removelast_length,trR_length,map_length. reflexivity.
Qed.
Local Transparent enough.
