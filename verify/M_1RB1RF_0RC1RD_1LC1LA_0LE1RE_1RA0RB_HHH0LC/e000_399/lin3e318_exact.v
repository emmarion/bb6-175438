From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e229_last lin3e41_tow lin3e38_up lin3e8_arith lin3e27_geo lin3e257_gate lin3e257_exit lin3e315_prefix lin3e315_cut.
Import ListNotations.
From L3 Require Import lin3e227_upper lin3e313_index lin3e318_ratio lin3e318_three lin3e318_probe.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cap_exact d s r M :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 (cap d r (length (rsOf s)) M <-> outR d r (length (rsOf s)) <= M).
Proof.
 intros D (( _ & _ & G & _) & _) (_ & _ & H).
 change (GeoL (dlam d) (dkap d) (rsOf s)) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rsOf s with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct (rsOf s);[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ 0 _ r G B)) as T.
 assert (E:length (trR 0 r (map (gOut 0) (rsOf s)))=S (length (rsOf s)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR 0 r (map (gOut 0) (rsOf s))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E. injection E as E. rewrite <-E.
 unfold outR. rewrite <- (exit_value _ _ _ _ L T). unfold cap.
 rewrite <- (geo_last _ _ _ _ T),<-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;lia).
 split;[apply (vL_mono _ L)|apply (vL_mono' _ L)].
Qed.
Lemma exact_cut d st r j M :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> (j<=length (rsOf st))%nat ->
 (cap d r j M <-> outR d r j<=M).
Proof.
 intros D A F B.
 assert (C:rsOf (trim st j)=firstn j (rsOf st)) by (destruct st as [[[rs G] a] b];reflexivity).
 pose proof (retained_first d r st j D A F) as R.
 rewrite <-C in R.
 pose proof (cap_exact d _ r M D (trim_inv _ _ j A) R) as X.
 rewrite C,firstn_length,Nat.min_l in X by exact B. exact X.
Qed.
Lemma scan_result d st r :
 let n:=length (rsOf st) in let i:=first_bad d r n in let j:=choice d r n in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> rapid d -> dM d<outR d r n ->
 (i<=j<=i+3)%nat /\ (j<=n)%nat /\
 (forall k,(k<j)%nat -> safe d r k) /\ (j=n \/ ~safe d r j) /\
 tollL (dP d)<=outR d r (i+3).
Proof.
 intros n i j D A F H N.
 pose proof (proj2 (proj2 (retained_first d r st 0 D A F))) as V.
 pose proof (proj1 (proj2 D)) as L.
 destruct (cut_at d r n L V (fun X=>Z.lt_irrefl _ (Z.lt_le_trans _ _ _ N
    (proj1 (scalar_room d st r D A F) X)))) as [I0 C].
 fold i in I0,C.
 pose proof (three_markers d r i H (fun X=>Nat.lt_irrefl _ (proj2 (C i) X))) as U.
 destruct H as (_ & _ & _ & M & B & _).
 assert (E:forall k,(k<i)%nat -> safe d r k).
 { intros k K. apply (proj2 (exact_cut d st r k _ D A F ltac:(unfold n in *;lia))).
   exact (Z.le_trans _ _ _ (under d r k _ L (proj1 (C k) K)) M). }
 assert (Z0:~safe d r (i+3)).
 { intro T. pose proof (under d r (i+3) _ L T). lia. }
 destruct (probe_spec 3 d r n i I0 E Z0) as (Bound & J & P & Q).
 exact (conj Bound (conj J (conj P (conj Q U)))).
Qed.
