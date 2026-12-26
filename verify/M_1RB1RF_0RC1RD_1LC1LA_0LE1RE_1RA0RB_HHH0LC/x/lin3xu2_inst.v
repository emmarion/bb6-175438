(* lin3xu2_inst: the premises of the cascade part are met by the frames in use.  Root and row-two frames (scale P2, modulus h = k + 5) and row-three frames (scale P4, h = k + 9);
   shape A (lin3xt9_core.visitA) is the case j = 0; the high entry's landing premise follows from the frame's residue (`high_land`), as for the lean law. *)
From L3 Require lin3xt9_core lin3xt9_inst lin3xd0_row lin3e775_law lin3e776_enough.
From L3 Require Import lin3e15_ucls lin3e15_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e276_trail lin3e316_wide.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr lin3e108_end lin3e227_upper.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e672_lean lin3e672_budget lin3e774_residue lin3e772_index lin3e38_lvl lin3e38_k2 lin3e257_measured lin3e103_asc.
From L3 Require Import lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu2_enter lin3xu2_row.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope Z_scope.

(* shape A as the strip j = 0: no marker but the last *)
Theorem strip0 P h x a b e :
 RegSz P -> (2<=h<P)%nat -> windowed P h x -> lin3xt9_core.ddSlot P x e a b -> lin3xt9_core.bandA P x ->
 let '(n,T,v):=lin3e775_law.priceSeek P x in childOf (lin3e775_base.pos P a b (sixGap P-e) P) [] (P+(P-n))%nat n T v.
Proof.
 intros Rg H W S B. pose proof (visitB P h x a b e 0 Rg ltac:(lia) ltac:(lia) W S (proj2 (strip_zero P x ltac:(lia)) B)) as V.
 unfold cascade in V. destruct (lin3e775_law.priceSeek P x) as [[n T] v]. cbn [later] in V. exact (proj2 V).
Qed.
(* the last landing, from the frame's residue *)
Theorem high_land d x : let P:=dP d in
 wide d -> (2<=P)%nat -> (dh d<=P-1)%nat -> x mod mZ (dh d)=dc d -> RangeZG (dcl d) (P-1) (x-tollL P+tollL (P-1)) ->
 0<=UKg (P-1)-UKg P+x /\ LandG (dcl d) (P-1) (Z.to_N (UKg (P-1)-UKg P+x)).
Proof.
 intros P W P2 H R B. replace (UKg (P-1)-UKg P+x) with (UKg (P-1)-(UKg P-x)) by ring.
 exact (lower_landing d x (P-1) W ltac:(unfold leanAt;fold P;split;[lia|split;[exact H|exact (conj R B)]])).
Qed.
(* any row whose frame has the root's scale and residue (rows of lin3e257_measured.lowD) *)
Theorem cascade_low ka w r rs g R j :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+j<P)%nat -> lin3xd0_row.shortScan d r rs -> x mod mZ (dh d)=dc d -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (cascadeBack P j x g R).
Proof.
 intros d P x K J Scan Md On Fee. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (cascade_row d r rs g R j Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fee).
Qed.
Theorem high_low ka w r rs g R i :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+S i<P)%nat -> highScan d r rs -> x mod mZ (dh d)=dc d -> onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (highBack P i x g R).
Proof.
 intros d P x K J Scan Md On Fee. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (high_row d r rs g R i Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fee).
Qed.
Theorem lean_low ka w r rs g R i :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+S i<P)%nat -> highScan d r rs -> x mod mZ (dh d)=dc d -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (leanBack P i x g R).
Proof.
 intros d P x K J Scan Md On Fell. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (lean_row d r rs g R i Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fell).
Qed.
