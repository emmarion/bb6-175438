From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e223_place lin3e38_fin lin3e34_tr lin3e38_k2 lin3e227_upper lin3e27_geo lin3e38_up lin3e229_last.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition highLast ka d st := last (newLv (KR (upperP ka)) d (rsOf st)) 0.
Definition fits ka d st := capSb lam2 (kap2K ka) (M2K ka) d (rsOf st)=true.
Definition boundedU ka x :=
 x mod mZ (ka+5)=c2K ka /\ 0<=x /\ 4*x<=4^Z.of_nat (upperP ka).
Lemma high_last ka d st : (3<=ka)%nat -> UpPre ka d st -> fits ka d st ->
 boundedU ka (highLast ka d st) /\ 0<=vL lam2 (kap2K ka) d /\
 exists tl, length tl=length (rsOf st) /\ GeoL lam2 (kap2K ka) (d::tl) /\
 highLast ka d st=last (d::tl) 0.
Proof.
 intros K [[T G] F] H.
 pose proof (lvk2_K ka K) as A. fold (upperP ka) in A.
 pose proof (cross_core _ _ _ _ _ _ _ _ _ _ A (rsOf st) d 4096%N T F
   (capSb_ok _ _ _ _ _ H) (N.le_refl _)) as B.
 cbv zeta in B. rewrite <- (newLv_eq _ _ eq_refl) in B.
 destruct B as (_ & (_ & _ & R & V) & L & _ & _ & C & X & _ & _ & tl & E).
 unfold highLast. split.
 - unfold boundedU. split;[exact C|].
   destruct A as (_ & _ & _ & L0 & _).
   unfold M2K in X. fold (upperP ka) in X.
   clear - X L0. lia.
 - rewrite E in V,R,L |- *. split;[exact (Forall_inv V)|].
   exists tl. cbn [length] in L. exact (conj (Nat.succ_inj _ _ L) (conj R eq_refl)).
Qed.
Lemma risingU ka d e st st' : (3<=ka)%nat ->
 UpPre ka d st -> fits ka d st -> UpPre ka e st' -> fits ka e st' ->
 e=lam2*d+kap2K ka ->
 (length (rsOf st')=length (rsOf st) \/ length (rsOf st')=S (length (rsOf st))) ->
 highLast ka d st<=highLast ka e st'.
Proof.
 intros K P F Q B E L.
 destruct (high_last _ _ _ K P F) as (_ & V & rs & J & R & X).
 destruct (high_last _ _ _ K Q B) as (_ & _ & ss & M & T & Y).
 rewrite X,Y. eapply last_rises;[|exact E|exact V|exact R|exact T|rewrite J,M;exact L].
 exact (proj1 (proj2 (lvk2_K ka K))).
Qed.
