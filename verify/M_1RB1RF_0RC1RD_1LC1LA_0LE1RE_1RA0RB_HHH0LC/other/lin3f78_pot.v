From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e82_word lin3e111_marg lin3e714_reserve lin3f10_guard lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lval mqZ mdZ mrZ.
Definition ivOf (s:sst) : Z := let '(_,_,_,Iv) := s in Iv.
Definition szOf (s:sst) : nat := let '(_,_,q,_) := s in q.
Definition hdOf (s:sst) : list nat := let '(_,Hd,_,_) := s in Hd.
Lemma p4_gt q : 0<p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma iv_window r X kd hd y b st :
 rOK r -> 0<=X -> margin r X kd hd y b st ->
 szOf st=y /\ hok (hdOf st)=true /\ -4*p4 y<ivOf st<4*p4 y.
Proof.
 intros R HX (F & m & M & B). destruct st as [[[k Hd] q] Iv].
 cbn in F. destruct F as (-> & _ & -> & _).
 assert (K:0<=keep kd X) by (unfold keep;destruct (isV kd);lia).
 pose proof (p4_gt y) as P.
 unfold rOK in R. unfold zl in B. unfold Mg in M. cbn [szOf ivOf hdOf].
 destruct Hd as [|h [|h2 t]].
 - assert (Mp:0<m-keep kd X) by nia. split;[reflexivity|]. split;[reflexivity|]. lia.
 - destruct M as (Hh & M).
   assert (Mp:0<m-keep kd X) by nia.
   assert (Hn:0<=Z.of_nat h*(4*p4 y)<=4*p4 y) by nia.
   split;[reflexivity|]. split;[cbn [hok];apply Nat.leb_le;exact Hh|]. lia.
 - contradiction.
Qed.
