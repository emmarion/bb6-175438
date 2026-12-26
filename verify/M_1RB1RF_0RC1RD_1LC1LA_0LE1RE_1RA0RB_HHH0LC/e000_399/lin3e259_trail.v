From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e34_tr lin3e38_up lin3e257_exit lin3e257_gate lin3e257_budget lin3e259_origin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trailAt d r := outR d (undoR d r).
Definition rebuildOne d r (v:fields) : lst :=
 let '(n,G,a,b):=v in (map (trailAt d r) (seq 0 n),G,a,b).
Lemma trail_value d r x xs j :
 LvD d -> GeoL (dlam d) (dkap d) (x::xs) ->
 Firstd d r (x::xs) -> j<=length xs ->
 nth j (x::xs) 0%Z=trailAt d r j.
Proof.
 intros D G (_ & _ & E) L. pose proof (proj1 (proj2 D)) as B.
 change (r=scaleR d x) in E. unfold trailAt. rewrite E,undo_scale by exact D.
 unfold outR,exitR. rewrite <-(geoL_nth _ _ _ _ _ G L).
 rewrite Z.mul_comm,Z.div_mul by (apply Z.pow_nonzero;lia).
 symmetry. apply exact_quotient;[lia|unfold vL;ring].
Qed.
Theorem one_exact d r s :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> rebuildOne d r (brief s)=s.
Proof.
 destruct s as [[[rs G] a] b]. intros D ((_ & _ & H & _) & _) F.
 assert (E:map (trailAt d r) (seq 0 (length rs))=rs).
 { symmetry. apply nth_ext with (d:=0%Z) (d':=trailAt d r 0).
   - rewrite length_map,length_seq. reflexivity.
   - intros j J. rewrite map_nth,seq_nth by exact J.
     destruct rs as [|x xs];[inversion J|].
     exact (trail_value d r x xs j D H F ltac:(cbn [length] in J;lia)). }
 cbn [rebuildOne brief]. rewrite E. reflexivity.
Qed.
Local Opaque betweenD incoming recover rebuildOne.
