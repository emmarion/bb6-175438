From L3 Require lin3e257_budget lin3e258_forecast lin3e263_rule lin3e263_scheme.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e258_forecast.
Import ListNotations.
From L3 Require Import lin3e263_scheme lin3e263_rule.
Local Open Scope nat_scope.
Lemma full_form mode Q s :
 dated mode Q (brief s) -> fullAt Q=true ->
 exists rs G g gf, s=(rs,G,Some g,Some gf).
Proof.
 intros (_ & E & _) H. unfold fullAt in H. apply Nat.eqb_eq in H.
 rewrite brief_phase,H in E.
 destruct s as [[[rs G] [g|]] [gf|]];try discriminate.
 do 4 eexists;reflexivity.
Qed.
Local Opaque betweenD lin3e259_origin.recover forecast lin3e255_tick.tick localOK lin3e261_pay.birthOK lin3e259_index.clockAt lin3e263_age.countAt lin3e263_age.upperTime fullAt.
