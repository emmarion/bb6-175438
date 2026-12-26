(* lin3ya0_z_ex6u_fast: lin3ex6u_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3w48_fast lin3ya0_z_w48_fast lin3w48_pow lin3ya0_z_w48_pow lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3e221_loop lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_fast lin3ya0_z_w48_fast lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3ex6u_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Local Notation allZ := lin3y01g_cap.allZ.
Local Opaque mulU mulD powU powD lxU lamD kU kL mxU lin3w08_pow.muD decD leS zpU zpD.
Definition tightE (e:ent) (U I X:Z) : bool := if 0<=?X then leZ (mulU (5,0) (mulU (gUe e U I) (eKU e))) (mulD (16336,0) (eTD e)) else false.
Definition cornE (j:nat) (e e2:ent) (U I X:Z) : bool :=
 if 0<=?X then leZ (mulU (1,39) (mulU (powU (eLU e) 7) (mulU (gUe e2 U I) (mulU (mulU (eMU e) (powU (eLU e) 3)) (eKU e)))))
  (mulD (16336,0) (mulD (1,36+16*Z.of_nat j) (1,X))) else false.
Definition highLE (e:ent) (U I X:Z) : bool := if 0<=?X then leZ (mulU (16336,4) (eTU e)) (mulD (gDe e U I) (eKL e)) else false.
Definition zeroLE (e:ent) (U X:Z) : bool := if 0<=?X then leZ (mulU (1,12) (mulU (zpU (eLU e) U) (eKU e))) (mulD (4095*16336,3) (eTD e)) else false.
Local Tactic Notation "entryL" reference(E) reference(T) := unfold E,gUe,gDe,direct,entOf;cbn [eMU eLU eMD eLD eKU eKL eTD eTU];unfold T,topD,topU,gU,gD;reflexivity.
Section Tests.
Variables (k j:nat) (U I X:Z).
Lemma tight_l : tightE (direct k X j) U I X=lin3ya0_z_w48_c_y01g_fast.tightLZ k j U I X. Proof. entryL tightE lin3ya0_z_w48_c_y01g_fast.tightLZ. Qed.
Lemma corn_l : cornE j (direct k X j) (direct k X (S j)) U I X=lin3ya0_z_w48_c_y01g_fast.cornLZ k j U I X. Proof. entryL cornE lin3ya0_z_w48_c_y01g_fast.cornLZ. Qed.
Lemma high_l : highLE (direct k X j) U I X=lin3ya0_z_w48_c_y01g_fast.highLZ k j U I X. Proof. entryL highLE lin3ya0_z_w48_c_y01g_fast.highLZ. Qed.
Lemma zero_l : zeroLE (direct k X j) U X=lin3ya0_z_w48_c_y01g_fast.zeroLZ k j U X. Proof. entryL zeroLE lin3ya0_z_w48_c_y01g_fast.zeroLZ. Qed.
End Tests.
Section Table.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition cutF (e:ent) (u mu:Z) : bool := (4<=?u) &&& highLE e u (u/2) X &&& highLE e u (u/2-2) X &&& zeroLE e mu X.
Lemma cut_l i u mu : cutF (direct ka X i) u mu=cutT ka X i u mu.
Proof. unfold cutF,cutT. rewrite !high_l,zero_l. reflexivity. Qed.
Definition numsF : bool :=
 let tb:=lin3ya0_z_w48_fast.table ka X (S (S M)) in let g:=getE ka X tb in
 tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X &&& tightE (g 1%nat) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X &&&
 allZ (fun j=>cornE (S j) (g (S j)) (g (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&&
 cutF (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>cutF (g (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c)).
Theorem nums_l : numsF=numsT ka M c X m hx qx D.
Proof.
 unfold numsF,numsT. cbv zeta. rewrite !get_eq,!tight_l,cut_l.
 rewrite (all_l (fun j=>cornE (S j) (getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)
  (fun j=>lin3ya0_z_w48_c_y01g_fast.cornLZ ka (S j) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)) by (intro j;rewrite !get_eq;apply corn_l).
 rewrite (all_l (fun j=>cutF (getE ka X (lin3ya0_z_w48_fast.table ka X (S (S M))) (S j)) (tz D j) (mz hx D j-1)) (fun j=>cutT ka X (S j) (tz D j) (mz hx D j-1))) by (intro j;rewrite get_eq;apply cut_l).
 reflexivity.
Qed.
Definition rowsF (C Q:Z) : bool := chainT M c m hx qx D &&& sizesT ka M c hx D &&& tiesT M c D &&& growT M X m hx qx D C Q &&& frontT M c qx D &&& numsF.
Lemma rows_l C Q : rowsF C Q=rowsT ka M c X m hx qx D C Q. Proof. unfold rowsF,rowsT. rewrite nums_l. reflexivity. Qed.
End Table.
Definition tableF (N:nat) (r:LineLevel) : bool :=
 rowsF (level N) (N-2) (indexC r) (lin3w48_c_y01g_num.scaleZ (level N)) (lM r) (idx (lU r)) (quo (lU r)) (datesZ (N-2) (lCut r)) (startZ r) (endZ r).
End WidthS.
