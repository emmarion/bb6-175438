From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e20_zone lin3e41_tow lin3e570_row lin3e525_tick lin3e41_fin lin3e572_real lin3e39_inst lin3e572_depth lin3e27_geo lin3e305_room.
Import ListNotations.
From L3 Require Import lin3e566_stream lin3e566_core lin3e570_slots lin3e644_floor lin3e768_proj.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice rowGap feeAt.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e305_room.
Local Open Scope nat_scope.
Lemma fourth_cap k :
 let d:=desc (thirdData k 0) in
 7<=k ->
 (kapLv (dlam d) (dkap d) (dP d)<=lamNext (dlam d)*4^Z.of_nat (Pnx (dP d)))%Z.
Proof.
 intros d K. pose proof (kappa_limit k (S 2) ltac:(lia)) as F.
 unfold row_scale in F. rewrite (kapT_S k 2), (lamT_S 2), (PL_S k (S 2)) in F.
 cbv beta iota zeta delta [d thirdData desc d4K dlam dkap dP]. exact F.
Qed.
Lemma last_toll d r h :
 let u:=localDate (S h) in let P:=dP d in let G:=rowGap d r h in
 (16<=dlam d)%Z -> (0<=dkap d)%Z ->
 (kapLv (dlam d) (dkap d) P<=lamNext (dlam d)*4^Z.of_nat (Pnx P))%Z ->
 rowReady d r h -> (4*4^Z.of_nat P<=rowPrice d r (u+3))%Z ->
 (tollL (Pnx P)<=further P (rowPrice d r (u+3)) (feeAt d r u) (savedAt d r u G))%Z.
Proof. intros u P G L B C D E. exact (child_toll d r h L B C D E). Qed.
