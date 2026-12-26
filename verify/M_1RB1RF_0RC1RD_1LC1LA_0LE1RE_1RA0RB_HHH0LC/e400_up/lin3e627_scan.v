From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3e9_inv lin3e230_enter lin3e20_zone lin3e34_tr lin3e41_tow lin3e9_unit lin3e526_path lin3e525_bridge lin3e540_touch lin3e223_place lin3e570_row lin3e573_order lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e11_inv lin3e627_arrive lin3e627_cost.
Local Open Scope nat_scope.
Definition restRow P G a b t R :=
 trailR [G] (den (runsA P a (runsB P b (runsZ (Pnx P) t R))) 0inf).
Definition atLoss d r u j l G a b t R dst :=
 let P:=dP d in let h:=valueAt d r u j in
 let gs:=gapsOf P (rowList d r u) in
 exists s n Y Bs s2 n2 Y2,
 (s<=2*LpN (S P))%N /\ (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z /\
 (s2<=2*LpN (S P))%N /\ (Z.of_N Y2-Z.of_N (bOf (S P) s2)=h)%Z /\
 (dM d<h)%Z /\
 (List.map Z.of_N (rev Bs) ++ [Z.of_N (6+3*s2+n2)] =
    Z.of_N (6+3*s+n) :: List.map (fun i=>KU P+6-3*valueAt d r u i)%Z (seq 0 j)) /\
 dst=upAt P (ls l (btoks Bs)) s2 n2 Y2 (trailR (skipn j gs) (restRow P G a b t R)).
Theorem cut_scan d r u j l G a b t R c :
 let P:=dP d in let row:=lvOf P (rowList d r u,G,a,b) in
 firstLoss d r u j -> entering P (rowIn d r u) (row::t) R l c ->
 exists dst,c -[tm]->* dst /\ atLoss d r u j l G a b t R dst.
Proof.
 intros P row ((_ & X & _) & _ & Through) (s & n & Y & A & B & ->).
 destruct (Through s n Y l (restRow P G a b t R) A B) as (Bs & s2 & n2 & Y2 & L & E & Pay & Path).
 unfold row,lvOf. rewrite denZ_cons,trailR_app.
 eexists. split;[exact Path|]. exists s,n,Y,Bs. exists s2,n2,Y2.
 exact (conj A (conj B (conj L (conj E (conj X (conj Pay eq_refl)))))).
Qed.
Definition cutoffAt n Fb Q depth d r u j G a b t R dst :=
 exists l,savedLeft depth (freeLeft n Fb Q) l /\ atLoss d r u j l G a b t R dst.
Theorem depth_cut n Fb Q depth d r u j G a b t R z c :
 let k:=level n in let P:=dP d in let row:=lvOf P (rowList d r u,G,a,b) in
 transfers (S depth) (upperP k) (atDate k Q) z P (rowIn d r u) (row::t) ->
 firstLoss d r u j -> freeAt n Fb R Q z c ->
 exists dst,c -[tm]->+ dst /\ cutoffAt n Fb Q (S depth) d r u j G a b t R dst.
Proof.
 intros k P row H Cut Free.
 destruct (free_up _ _ _ _ _ _ Free) as (s & m & Y & Data & A & E & Eq).
 assert (Start:entering (upperP k) (atDate k Q) z R (freeLeft n Fb Q) c).
 { exists s,m,Y. exact (conj A (conj E Eq)). }
 destruct (descend _ _ _ _ _ _ _ _ _ _ H Start) as (l & mid & Save & _ & Move & Here).
 destruct (cut_scan d r u j l G a b t R mid Cut Here) as (dst & Path & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (Move (Nat.lt_0_succ _)) Path)|]. exists l. exact (conj Save End).
Qed.
