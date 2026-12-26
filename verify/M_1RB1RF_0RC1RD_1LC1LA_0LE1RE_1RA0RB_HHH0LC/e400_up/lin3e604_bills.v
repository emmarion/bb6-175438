From L3 Require lin3e459_join lin3e459_msg lin3e459_word lin3e460_exit lin3e465_exit lin3e470_exit lin3e604_fees lin3e604_parts lin3e604_table.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e604_fees lin3e604_table lin3e604_parts lin3e459_msg lin3e459_word lin3e459_join lin3e460_exit lin3e465_exit lin3e470_exit.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque charge paid6 last_markers old_obj6 lin3e130_cy.ilen.
Lemma high_price T z : high_credit T z -> z<=8*charge.
Proof.
 intros (R & base & it & W & Rt & g & its & more & high &
  _ & G & F & _ & M & _ & B & _ & A & ->).
 destruct low_price as (L & O & _).
 destruct middle_price as (X & Y & Z0 & _).
 unfold total6,paid_tags6,paid_items6.
 pose proof (paid_price _ G).
 pose proof (read_price _ _ F).
 pose proof (under_charge _ _ L tags_fit).
 pose proof (singleton_price _ _ O fits_word).
 pose proof (under_charge _ _ X M).
 pose proof (singleton_price _ _ Y B).
 pose proof (under_charge _ _ Z0 A).
 clear - H H0 H1 H2 H3 H4 H5. lia.
Qed.
Lemma terminal_price r z : terminal_credit r z -> z<=12*charge.
Proof.
 intros (rest & u & loose & (base & v & last & _ &
   (gf & w & word & (T & a & marks & _ & H & _ & _ & M & ->) &
   _ & _ & W & ->) & _ & L & ->) & _ & F & ->).
 destruct middle_price as (_ & _ & _ & D & E).
 destruct (late_price (Z.of_nat r)) as [X Y].
 pose proof (high_price _ _ H) as A.
 pose proof (under_charge _ _ D M) as A1.
 pose proof (under_charge _ _ E W) as A2.
 pose proof (under_charge _ _ X L) as A3.
 pose proof (under_charge _ _ Y F) as A4.
 clear - A A1 A2 A3 A4. lia.
Qed.
