From L3 Require lin3exd_stop lin3xv1_kidm lin3xv1_kid lin3x05_child lin3x05_guard lin3ex7_c_w28_child lin3ex7_c_y03_gap lin3exg_class lin3exf_root lin3exg_edge lin3e697_power lin3e555_order lin3e309_factors lin3i20_start lin3e259_index lin3e671_law lin3e83_law lin3e27_geo lin3e9_unit lin3e227_upper lin3e223_place lin3e695_law.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv2_kid (stage lin3xv2, COVER-ROOT): THE OCCUPIED GAP OF THE CHILD ALWAYS HOLDS.
   occ_gap_always: at every level k >= 7 with 64 <= pK k and an ODD root date, lin3x05_child.occGap k holds (the marker S C / 2 + 1 of date C+1 stands at least two
   past the wide marker).  Reason: the root date's window (lin3exg_class.rwinx, odd) bounds paired^a Y from below by A; one date later, two markers lower,
   the gain is paired^(a-1) lam2^4, and lin3ex7_c_w28_child.occ_gap needs only lam2 2^35 A <= that gain times cL20 4096 Y: true with about 27 bits to spare,
   the constant 2^37 mu^2 Ex <= lam1 2^32 lam2^2 cL20 4096 (vm_compute).  No premise on the contact, the residue or the route.
   Hence (left_only_missing) lin3xv1_kidm.kidLeft is exactly the MISSING root: not First, AP < contact < toll.  Its second case (odd date, contact <= AP, occGap false) is EMPTY.
   Not a statement that the machine never halts. *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation paired := lin3e697_power.paired.
Local Opaque rootDate pK.
Lemma const_ok : 2^37*(lin3e27_geo.muL lin3e27_geo.lam2)^2*lin3exg_edge.Ex<=68317413375*2^32*lin3e27_geo.lam2^2*(lin3i20_start.cL20*4096).
Proof. vm_compute. discriminate. Qed.
Theorem occ_gap_always k : (7<=k)%nat -> 64<=pK k -> (rootDate k mod 2=1)%nat -> lin3x05_child.occGap k.
Proof.
 intros K P Od. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (R1 & _).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as D.
 destruct ev.
 { exfalso. rewrite D in Od. replace (Z.to_nat (2*a+0)) with (2*Z.to_nat a)%nat in Od by lia. rewrite Nat.mul_comm,Nat.Div0.mod_mul in Od. discriminate. }
 assert (Dn:rootDate k=(2*Z.to_nat a+1)%nat) by (rewrite D;lia).
 apply (lin3ex7_c_w28_child.occ_gap k (Z.to_nat (a-1)) K P).
 - rewrite (lin3ex7_c_y03_gap.mark_next (rootDate k) (Z.to_nat a) Dn). lia.
 - rewrite (lin3ex7_c_y03_gap.gain_ev lin3e27_geo.lam2 (S (rootDate k)) (a-1) 4 ltac:(rewrite Dn;lia) ltac:(lia) ltac:(lia)).
   unfold lin3exg_class.rwinx in W. unfold lin3exf_root.XR in W. unfold lin3e309_factors.base_power.
   set (Y:=lin3e83_law.Yq k 20 5) in *. set (AA:=2^pK k) in *.
   assert (Y0:0<Y) by (unfold Y;rewrite lin3exd_stop.Yq_closed;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
   assert (Pe:paired^a=paired^(a-1)*(lin3e27_geo.muL lin3e27_geo.lam2*lin3e27_geo.lam2)) by (replace a with (a-1+1) at 1 by lia;rewrite Z.pow_add_r,Z.pow_1_r by lia;reflexivity).
   rewrite Pe in W. destruct W as (_ & W).
   set (g:=paired^(a-1)) in *. assert (G0:0<=g) by (unfold g;apply Z.pow_nonneg;vm_compute;discriminate).
   set (mu:=lin3e27_geo.muL lin3e27_geo.lam2) in *. set (l:=lin3e27_geo.lam2) in *. set (E:=lin3exg_edge.Ex) in *. set (c:=lin3i20_start.cL20*4096) in *.
   pose proof const_ok as Co. fold mu l E c in Co.
   assert (L1:0<68317413375*2^32) by reflexivity.
   assert (gY:0<=g*Y) by lia.
   apply (Z.mul_le_mono_pos_l _ _ (68317413375*2^32) L1).
   assert (S1:68317413375*2^32*(l*2^35*AA)=l*2^35*(68317413375*2^32*AA)) by ring.
   assert (Lp:0<l) by reflexivity.
   assert (S2:l*2^35*(68317413375*2^32*AA)<=l*2^35*(4*mu*E*(g*(mu*l)*Y))) by (apply Z.mul_le_mono_nonneg_l;[lia|lia]).
   assert (S3:l*2^35*(4*mu*E*(g*(mu*l)*Y))=(2^37*mu^2*E)*(l^2*(g*Y))) by ring.
   assert (S4:(2^37*mu^2*E)*(l^2*(g*Y))<=(68317413375*2^32*l^2*c)*(l^2*(g*Y))) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;[lia|exact gY]|exact Co]).
   assert (S5:(68317413375*2^32*l^2*c)*(l^2*(g*Y))=68317413375*2^32*(g*l^4*(c*Y))) by ring.
   change ((mu*l)^(a-1)) with g. lia.
Qed.
(* the child's left-over root kind is the missing root and nothing else *)
Theorem left_only_missing k : (7<=k)%nat -> 64<=pK k -> lin3xv1_kidm.kidLeft k ->
 ~lin3e695_law.rootFirst k (rootDate k) /\ lin3e9_unit.AP (lin3e223_place.upperP k)<lin3x05_guard.contact k<lin3e227_upper.tollL (lin3e223_place.upperP k).
Proof.
 intros K P L. destruct (proj1 (lin3xv1_kidm.left_shape k) L) as (F & T & [A|(O & _ & G)]);[tauto|].
 exfalso. exact (G (occ_gap_always k K P O)).
Qed.
