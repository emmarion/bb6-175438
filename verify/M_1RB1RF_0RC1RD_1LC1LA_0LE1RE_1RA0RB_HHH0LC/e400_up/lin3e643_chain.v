From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e514_deficit lin3e555_age lin3e570_ready lin3e570_row lin3e573_order lin3e617_lift lin3e617_path lin3e626_clock lin3e643_recognize.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e570_row lin3e570_ready lin3e573_order lin3e617_path lin3e626_clock.
Import ListNotations.
From L3 Require Import lin3e643_recognize lin3e617_lift lin3e514_deficit lin3e555_age lin3e221_loop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowIn childClock lin3e570_chain.overRow lin3e583_block.routePaid.
Fixpoint named (ds:chain) P f : Prop :=
 match ds with
 | []=> True
 | (d,r)::xs=>P=dP d /\ f=rowIn d r /\ (0<capital d r)%Z /\
    named xs (Pnx (dP d)) (childClock d r)
 end.
Lemma clock_same A B j : length A=length B -> clockAt A j=clockAt B j.
Proof. intro E. pose proof (caller_clock A j) as M. rewrite E in M. pose proof (caller_clock B j). lia. Qed.
Theorem identify_callers ds P f z C g j t :
 callers ds P f z C g j t -> forall es,
 length ds=length es -> named es P f -> due es j ->
 callers es P f z C g j t.
Proof.
 intro H. induction H as [P f j t|d r xs z w C g j t R O H IH];
  intros [|[e s] ys] Len N B;cbn [length] in Len;try discriminate.
 - constructor.
 - destruct N as (E & F & Pos & Next). destruct B as [U V].
   injection Len as Len. rewrite (clock_same xs ys j Len) in O.
   destruct (replace_caller d r e s _ _ _ E F Pos R (U _ (le_n _)) O) as [T A].
   rewrite E,F. rewrite E in R. rewrite <-E,<-A in Next.
   pose proof (IH ys Len Next V) as K. rewrite E,A in K.
   exact (oneCaller e s ys z w C g j t R T K).
Qed.
Local Opaque clockAt.
Theorem identify_pending n Fb R D P g j t c E :
 lin3e617_lift.pending n Fb R D P g j t c ->
 length D=length E -> named E (upstairs (level n)) (ageBase (level n)) -> due E j ->
 lin3e617_lift.pending n Fb R E P g j t c.
Proof.
 intros (z & A & B & C) L N U.
 exists z. rewrite <-(clock_same D E j L).
 exact (conj A (conj (identify_callers _ _ _ _ _ _ _ _ B E L N U) C)).
Qed.
