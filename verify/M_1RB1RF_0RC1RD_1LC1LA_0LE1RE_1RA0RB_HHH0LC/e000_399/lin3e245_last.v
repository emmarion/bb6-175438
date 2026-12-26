From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e27_geo lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e39_inst lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e40_lvg lin3e38_lvl lin3e244_cap lin3e229_last.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition frontLast ka d st := last (newLv (KR (front3 ka)) d (rsOf st)) 0.
Definition fits3 ka d st := capS lam3 (kap3K ka) (M3K ka) d (rsOf st).
Definition bounded3 ka x :=
 x mod mZ (ka+7)=c3h ka /\ 0<=x /\ 4*x<=4^Z.of_nat (front3 ka).
Lemma front_last ka d st : (3<=ka)%nat -> aligned3 ka d st -> fits3 ka d st ->
 bounded3 ka (frontLast ka d st) /\ 0<=vL lam3 (kap3K ka) d /\
 exists tl, length tl=length (rsOf st) /\ GeoL lam3 (kap3K ka) (d::tl) /\
 frontLast ka d st=last (d::tl) 0.
Proof.
 intros K [[T G] F] H.
 pose proof (lvg3_K ka K) as A. change (PL ka 2) with (front3 ka) in A.
 pose proof (crossG_core _ _ _ _ _ _ _ _ _ _ _ A (rsOf st) d 4096%N T F
   H (N.le_refl _)) as B.
 cbv zeta in B. rewrite <- (newLv_eq _ _ eq_refl) in B.
 destruct B as (_ & (_ & _ & R & V) & L & _ & _ & C & X & _ & _ & tl & E).
 unfold frontLast. split.
 - unfold bounded3. split;[exact C|].
   destruct A as (_ & _ & _ & L0 & _).
   unfold M3K in X. change (PL ka 2) with (front3 ka) in X.
   clear - X L0. lia.
 - rewrite E in V,R,L |- *. split;[exact (Forall_inv V)|].
   exists tl. cbn [length] in L. exact (conj (Nat.succ_inj _ _ L) (conj R eq_refl)).
Qed.
Lemma rising3 ka d e st st' : (3<=ka)%nat ->
 aligned3 ka d st -> fits3 ka d st -> aligned3 ka e st' -> fits3 ka e st' ->
 e=lam3*d+kap3K ka ->
 (length (rsOf st')=length (rsOf st) \/ length (rsOf st')=S (length (rsOf st))) ->
 frontLast ka d st<=frontLast ka e st'.
Proof.
 intros K P F Q B E L.
 destruct (front_last _ _ _ K P F) as (_ & V & rs & J & R & X).
 destruct (front_last _ _ _ K Q B) as (_ & _ & ss & M & T & Y).
 rewrite X,Y. eapply last_rises;[|exact E|exact V|exact R|exact T|rewrite J,M;exact L].
 exact (proj1 (proj2 (lvg3_K ka K))).
Qed.
