From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_law lin3e17_bval lin3e22_aend lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e35_hcr lin3e20_zone lin3e767_cross lin3e767_merge lin3e702_origin lin3e702_cancel.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
Definition paidEnd p x W b :=
 let E:=KR p-4*x+Cw (S p) false in
 Ev W=4^Z.of_nat p*E-cK p /\
 Z.of_N b+Z.of_N (cellsW W)=KR p-3*x-3-E-2*Z.of_nat (S p)+Z.of_N (qK p).
Lemma count_end p a b G x w W v :
 (1<=p)%nat -> contactData p x G a b ->
 okG w -> length w=S p -> (idx w+LpN (S p)+1=a)%N ->
 Ev w=Z.of_N (bOf (S p) a)+Cw (S p) true ->
 Ev W=absT (Ev w+scale (S (S p))) G (dtsN p) ->
 (v+cellsW W+1=b+cellsW w+absQ G (dtsN p))%N ->
 paidEnd p x W v.
Proof.
 intros P (A & H & D & B) K L I Val End Q.
 pose proof (idx3 w (okG_fex _ K)) as J. rewrite L in J.
 pose proof (pow4_L (S p)) as F. fold (scale (S (S p))) in F.
 pose proof (origin_shift p) as O. fold (scale (S (S p))) in O.
 assert (E:Ev w+scale (S (S p))-Z.of_N (G-2)+6*Z.of_N (LpN p)-6=
           KR p-4*x+Cw (S p) false) by lia.
 rewrite absT_G,E in End by exact P.
 unfold paidEnd. split;[exact End|].
 rewrite absQ_G in Q by exact P.
 assert (R:(qK p=6*LpN p+qK (p-1))%N).
 { destruct p;[lia|]. cbn [qK]. replace (S p-1)%nat with p by lia. reflexivity. }
 lia.
Qed.
Lemma cost_end p x u b :
 (1<=p)%nat -> NF u -> length u=(2*p-2)%nat -> okG (wEof false u) ->
 paidEnd p x (u++[pB;pDp;pB]) b ->
 costData p x (idx (wEof false u)) (b+9)%N.
Proof.
 intros P N L K [V C].
 pose proof (Ev_wE false u N) as A. rewrite V in A.
 replace (S (length u)) with (2*S p-3)%nat in A by lia.
 pose proof (cells_wE false u N) as D.
 pose proof (idx3 _ (okG_fex _ K)) as E.
 assert (J:length (wEof false u)=PEof p) by (rewrite wE_length;unfold PEof;lia).
 rewrite J in E. pose proof (psiE_Ev _ _ K J) as F.
 unfold costData. rewrite <-same_PE,<-same_OG by lia.
 unfold PEc,OGc,CB. replace (S p-1)%nat with p by lia.
 change (offR (FO (S p) t1) (regN false)) with 1%N.
 replace (2*S p+2)%nat with (PEof p) by (unfold PEof;lia).
 unfold PEof in *. clear -A C D E F P. split;nia.
Qed.
