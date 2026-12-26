From L3 Require lin3e671_return lin3e695_turn lin3e696_final lin3e697_seven lin3e698_fourth lin3e698_second.
From Coq Require Import Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e671_return lin3e695_turn lin3e696_final lin3e697_seven lin3e698_second lin3e698_fourth.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_site.fourthAge.
Theorem prices_seven : firstPrices 7.
Proof.
 split;[|exact (proj2 root_seven)]. split;[|exact (proj2 second_seven _)].
 split;[split|exact I].
 - unfold lowerTests,firstTest. intro J.
   rewrite (proj1 second_seven),(proj1 lower_seven) in J.
   exact (False_rect _ (Nat.lt_irrefl 207 J)).
 - unfold firstTest. intro J. rewrite (proj1 lower_seven),(proj2 lower_seven) in J.
   exact (False_rect _ (Nat.lt_irrefl 49 J)).
Qed.
