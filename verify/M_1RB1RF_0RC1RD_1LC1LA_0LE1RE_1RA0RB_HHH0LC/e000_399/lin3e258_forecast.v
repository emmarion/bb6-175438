From L3 Require lin3e228_free lin3e230_cost lin3e255_clock lin3e257_budget lin3e257_div lin3e257_forget lin3e257_gate lin3e258_scale lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e38_up lin3e257_div lin3e230_cost lin3e257_gate lin3e257_budget lin3e257_forget lin3e258_scale.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition emit d (z:input) : Z :=
 let '(r,(n,_,a,b)):=z in
 match a,b with
 | Some g,Some gf=>thirdGap (dP d) gf-bill (dP d) (outR d r n) g/15
 | _,_=>0
 end%Z.
Definition forecast d r v := emit d (atR d (3-phaseR v) (r,v)).
Local Opaque lin3e255_tick.tick token lin3e9_unit.KR bill outR betweenD scaleR.
Lemma brief_phase s : phaseR (brief s)=digit s.
Proof. destruct s as [[[rs G] [a|]] [b|]];reflexivity. Qed.
Lemma forecast_skip d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> hasSpace s ->
 forecast d r (brief s)=forecast d (scaleR d r) (brief (slot d r s)).
Proof.
 intros D H F B. unfold forecast. rewrite !brief_phase,slot_digit by exact B.
 assert (N:digit s<3) by (destruct s as [[[rs G] [a|]] [b|]];[contradiction|..];cbn [digit];lia).
 replace (3-digit s) with (S (3-S (digit s))) by lia.
 unfold atR. rewrite Nat.iter_succ_r,(slot_next d s r D H F B). reflexivity.
Qed.
