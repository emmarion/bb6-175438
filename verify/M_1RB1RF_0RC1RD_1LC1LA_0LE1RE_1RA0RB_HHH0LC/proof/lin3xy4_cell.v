From L3 Require Import h95_to_xx3_read exi_to_xx3_fit d0_to_e18_cycle e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e556_to_i44_tape
 e702_to_xd9_head e726_to_xu2_inst e768_to_ya5_kstop e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res f57_to_xw7_clock f80_to_xv9_deep
 w58_to_xw2_room xe2_to_xy4_adic xy4_to_xz6_num.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e93_sweep.
Import lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
(* In the collision cell both entrances read the two frozen words
   together. Only the top rung and the required amount depend on the
   entrance. The same residue argument also covers the root. *)
Import lin3xw2_room.
Lemma rest_div D xx y b c p cc :
 (D | xx)%Z -> (D | b-cc)%Z -> (D | c-cc)%Z ->
 (D | 3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(-15*cc-27*p-42))%Z.
Proof.
 intros Vx Db Dc.
 replace (3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(-15*cc-27*p-42))%Z
   with (xx*(3*(1024*xx-128*(y-b)-32))+3*(b-cc)+12*(c-cc))%Z by ring.
 apply Z.divide_add_r; [apply Z.divide_add_r|]; [apply Z.divide_mul_l|apply Z.divide_mul_r|apply Z.divide_mul_r]; assumption.
Qed.
Definition clearFee P y b c :=
 let g:=lin3xy4_rest.restForm P y b c in let p:=2*P+2 in
 (0<g)%Z -> forall side,~lin3xw8b_num.thinL P (topB side p) (Z.of_N (needB side p)) (Z.to_N g).
Section Thin.
Variables (k i P:nat) (y b c:Z).
Hypothesis I : i+4<=k.
Hypothesis Ep : P=lin3e38_lvl.PL k (S i).
(* two powers: V = 16 (k + i + 10) *)
Local Notation a0 := (Z.of_nat k+Z.of_nat i+10)%Z.
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation Cc := (lin3e39_inst.cT k i).
Local Notation Kc := (-15*Cc-27*Z.of_nat P-42)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma thin_nums : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z ->
 (0<Kc /\ (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) /\ 0<=8*a0 /\ 2*(8*a0)<=2*Z.of_nat P+5 /\ (2^(2*(8*a0)) | 3*g1+Kc) /\ 12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*(8*a0)))%Z.
Proof.
 intros (Db & Dc).
 pose proof (lin3i43_lean.price_cone k i ltac:(lia)) as [(W1 & W2) P0]. rewrite <-Ep in W1,W2,P0.
 pose proof (lin3xz3_adic.size_low k i I) as Lo. rewrite <-Ep in Lo.
 assert (Thin:(12*lin3xw8b_num.thinF P+4*Kc+5000<2^(16*a0))%Z).
 { destruct (lin3xz3_adic.floors k i I) as ((_ & _ & _ & T) & Sq & _). rewrite <-Ep in T,Sq.
   rewrite lin3e93_sweep.p4_eq in T. pose proof (lin3xz3_adic.pow_floor k i) as H.
   unfold lin3e774_residue.scale in Sq,H. lia. }
 split;[lia|]. split;[exists (-5*Cc-15*Z.of_nat P-21)%Z;lia|].
 split;[lia|]. split;[lia|]. replace (2*(8*a0))%Z with (16*a0)%Z by ring. split;[|exact Thin].
 assert (Vx:(2^(16*a0) | X)%Z) by (rewrite lin3e134_tok.pow4_2 by lia;apply lin3ex5_tie.pow2_div;lia).
 exact (rest_div _ _ _ _ _ _ _ Vx Db Dc).
Qed.
Theorem thin_none : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z ->
 lin3e42_fast.RegA P -> clearFee P y b c.
Proof.
 intros D RA Pos side. destruct (thin_nums D) as (A1 & A2 & A3 & A4 & A5 & A6).
 refine (lin3xy4_rest.thinL_none P _ Kc (8*a0) g1 _ _ A1 A2 A3 _ A5 Pos (lin3xy4_rest.need_at P side RA) A6).
 all: unfold topB;destruct side;lia.
Qed.
End Thin.
(* The strip of a price past the first threshold. Its digits keep it off
   the last edge, so at most P-f markers drop before the word stops. *)
Local Notation charge := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Import lin3xu2_core.
Lemma strip_of P f y : lin3xz3_num.adicAt P f y -> (352*scale P<15*charge P y<=512*scale P)%Z -> exists j,j+f<=P /\ onStrip P j y.
Proof.
 intros Ad [Lo Up]. destruct (proj1 Ad) as (_ & _ & F2 & _). pose proof (Nat.div_mod_eq P 2).
 pose proof (lin3xz3_num.below_empty P f y Ad) as N. change (4^Z.of_nat P)%Z with (scale P) in *.
 destruct (strip_at P y (P-f) Lo) as (j & J & On).
 - pose proof (lin3xu2_seed.raise_closed (S (P-f)) P ltac:(lia)) as C. replace (S P-S (P-f)) with f in C by lia. rewrite lin3e774_residue.scaleS in C.
   unfold lin3e775_seed.lowStart. lia.
 - exists j. split;[lia|exact On].
Qed.
(* The reading of a strip from either entrance. On a positive strip the lowered charge is small, and the fee pays.
   Only strip 0, which has the near entrance, can leave a thin rest, and only with an older word. Off the thin set this rest
   pays or stands on a rung. *)
Theorem strip_read far P f h j y g w u v :
 lin3e42_fast.RegA P -> P mod 4=0 -> lin3xx3_fit.floorOK P f -> lin3xu2_seed.apart P h y -> h+j<P -> j+f<=P -> (far=true -> 1<=j) ->
 lin3xu2_row.contactOf far P y -> onStrip P j y -> lin3xv7_root.slotPrice P u v g w -> clearFee P y u v ->
 lin3ya4_miss1.visitRead P (fun R=>lin3xu2_row.stripBack far P j y g (runsB P w R)) (fun _=>lin3ya4_miss1.wordFront lin3f27_link.F1 w).
Proof.
 intros RA D4 Fo W J J2 J1 Sl On Ok Clear. destruct (lin3xw4_res.window_width P h y W) as (H2 & _).
 pose proof (lin3xw4_num.strip_fallen far P f h j y RA D4 H2 J J1 J2 Fo W Sl On) as Fa. unfold lin3xu2_row.stripBack.
 assert (Case:(w<>None -> (150*charge P (lowered P j y)<=3999*scale P)%Z) \/ (exists gf,w=Some gf) /\ j=0 /\ (3999*scale P<150*charge P y)%Z).
 { destruct w as [gf|];[|left;congruence]. destruct j as [|i].
   - unfold lowered. cbn [lin3xu2_seed.raise]. rewrite Z.sub_0_r. destruct (Z_le_gt_dec (150*charge P y) (3999*scale P)) as [L|L];[left;intros _;exact L|].
     right. split;[eauto|]. split;[reflexivity|lia].
   - left. intros _. pose proof (lin3xw4_num.strip_price P i y ltac:(lia) On). pose proof (lin3e774_residue.scale_pos P). lia. }
 destruct Case as [Bound|((gf & ->) & -> & L)].
 { destruct (lin3xu2_row.stripFall far P j y) as [ws [[[q n] T] last]].
   exact (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ Fa g w (proj2 (proj1 Ok)) (fun side=>or_introl (lin3xw3_fall.fall_pays _ _ _ _ _ _ _ _ _ Fa g w side RA Ok Bound))). }
 destruct far;[specialize (J1 eq_refl);lia|]. destruct Ok as ((_ & At) & -> & Yb & Zb). pose proof (proj1 At) as R1.
 destruct (lin3xy4_rest.rest_form P y u v RA (proj1 Yb) (proj1 Zb) ltac:(unfold lin3e774_residue.scale,lin3e772_index.chargeAt in L;lia) (strip_zero P y On)) as ((last & Ec) & Eg & Pos).
 cbn [lin3xu2_row.stripFall] in *. rewrite Ec in *.
 refine (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ Fa _ _ At _). intro side.
 destruct (lin3xw3_fall.fall_facts _ _ _ _ _ _ _ _ _ Fa) as (_ & _ & _ & _ & _ & _ & (Cb & _) & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by (clear;lia). pose proof (lin3xy4_rest.need_at P side RA) as Ne.
 destruct (lin3e722_place.good_fee P u v RA D4 Yb Zb) as (Fu & Fr). apply (proj1 (lin3xu3_num.rN_of _ 1 ltac:(lia))) in Fr.
 pose proof (Nat.div_mod_eq P 4) as Md. rewrite D4 in Md.
 rewrite R1,<-Eg. replace (P+P+2) with (2*P+2) by lia.
 destruct (lin3xw8b_num.pickL P (topB side (2*P+2)) _ (Z.to_N (lin3xy4_rest.restForm P y u v)) ltac:(unfold topB;destruct side;lia)
   Ne (needB side (2*P+2)) 1 eq_refl ltac:(lia) ltac:(rewrite Z2N.id by lia;clear - Fr C4 Ne Md Eg;lia) ltac:(rewrite Z2N.id by lia;clear - Cb Eg Fu Pos;lia)) as [T|[R|R]].
 - exfalso. exact (Clear Pos side T).
 - left. exact R.
 - right. split;[reflexivity|]. split;[discriminate|exact R].
Qed.
