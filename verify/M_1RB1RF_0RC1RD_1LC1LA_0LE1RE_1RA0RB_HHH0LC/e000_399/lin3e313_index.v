From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate lin3e8_arith.
Import ListNotations.
From L3 Require Import lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition admissible d r n :=
 (muL (dlam d)^Z.of_nat n*vL (dlam d) (dkap d) r <=?
  dlam d^Z.of_nat n*vL (dlam d) (dkap d) (dM d)).
Fixpoint first_bad d r n :=
 match n with
 | O => O
 | S k => if admissible d r k then S k else first_bad d r k
 end.
Lemma cut_at d r n :
 2<=dlam d -> 0<=vL (dlam d) (dkap d) r -> ~roomR d r n ->
 let j:=first_bad d r n in
 (j<=n)%nat /\ forall i, (i<j)%nat <-> roomR d r i.
Proof.
 intros L V. induction n as [|n IH];intros N j.
 - split;[exact (le_n _)|]. intro i. split;[unfold j;cbn;lia|].
   intro H. exfalso. apply N. exact (capS_anti _ _ _ _ i O L (conj V (Z.le_refl _)) (Nat.le_0_l _) H).
 - unfold j. cbn [first_bad]. destruct (admissible d r n) eqn:A; unfold admissible in A; [apply Z.leb_le in A|apply Z.leb_gt in A].
   + split;[exact (le_n _)|]. intro i. split.
     * intro H. exact (capS_anti _ _ _ _ n i L (conj V (Z.le_refl _)) ltac:(lia) A).
     * intro H. destruct (le_dec (S n) i) as [B|B];[|lia]. exfalso.
       apply N. exact (capS_anti _ _ _ _ i (S n) L (conj V (Z.le_refl _)) B H).
   + destruct (IH (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ A H))) as [B C]. exact (conj (le_S _ _ B) C).
Qed.
Definition crossing d r st j :=
 let rs:=rsOf st in let xs:=newLv (KR (dP d)) r rs in
 (j<=length rs)%nat /\ dM d<nth j xs 0 /\
 forall i,(i<=length rs)%nat -> (nth i xs 0<=dM d <-> (i<j)%nat).
Theorem first_crossing d st r :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 dM d<outR d r (length (rsOf st)) ->
 crossing d r st (first_bad d r (length (rsOf st))).
Proof.
 intros D A F N. pose proof (proj1 (proj2 D)) as L.
 pose proof (proj1 (proj2 (proj2 (proj1 A)))) as G.
 change (GeoL (dlam d) (dkap d) (rsOf st)) in G.
 assert (B:match rsOf st with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { pose proof (proj2 (proj2 F)) as H. destruct (rsOf st);[exact I|apply (vL_aff _ L);exact H]. }
 assert (V:0<=vL (dlam d) (dkap d) r).
 { pose proof (proj2 (proj2 (proj2 (proj1 A)))) as Y.
   pose proof (proj2 (proj2 F)) as H. change (Forall (fun a=>0<=vL (dlam d) (dkap d) a) (rsOf st)) in Y. destruct (rsOf st);[exact H|]. rewrite B. apply Z.mul_nonneg_nonneg;[lia|].
   exact (Forall_inv Y). }
 destruct (cut_at d r _ L V (fun H=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ N
    (proj1 (scalar_room d st r D A F) H)))) as [J Cut].
 pose proof (proj1 (geoL_next _ _ (KR (dP d)) _ r G B)) as T.
 unfold crossing,newLv.
 assert (E:length (trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf st)))=S (length (rsOf st)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf st))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E |- *. injection E as E.
 split;[exact J|].
 assert (P:forall i,(i<=length (rsOf st))%nat ->
    (nth i (r::xs) 0<=dM d <-> (i<first_bad d r (length (rsOf st)))%nat)).
 { intros i I0. rewrite Cut. exact (capL_exact _ L _ _ _ _ i T ltac:(lia)). }
 split;[|exact P]. apply Z.nle_gt. rewrite P by exact J. exact (Nat.lt_irrefl _).
Qed.
