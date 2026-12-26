(* lin3exk_o2 (exploration): the band edges of the occupied root law in integers, k A VARIABLE (notation of lin3exg_o2 / lin3exi_o2).
   V = lam1 2^32 2^p_k, U = Ex paired^a Y_k, odd date C = 2a+1:
     15A <= 352X           <->  15 mu U <= 88 V
     352X < 15A <= 472X    <->  88 V < 15 mu U <= 118 V
     route bound 23/4      <=   4 mu U <= 23 V  *)
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e227_upper lin3e671_law lin3e83_law lin3e27_geo lin3e573_order.
From L3 Require lin3e786_fields lin3x05_guard lin3exf_root lin3exf_size lin3exg_edge lin3exg_class lin3xe3_root lin3exi_o2 lin3e772_index lin3e774_residue lin3exk_law lin3exk_root.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation lam1 := 68317413375.
Notation mu := (muL lam2).
Notation XR := lin3exf_root.XR.
Notation Ex := lin3exg_edge.Ex.
Notation rwinx := lin3exg_class.rwinx.
Local Opaque rootDate valueAt upperP pK tollL.
Section At.
Variables (k:nat) (a:Z).
Hypotheses (K:(7<=k)%nat) (A0:0<=a) (W:rwinx false (2^pK k) (XR k a)).
Local Notation V := (lam1*2^32*2^pK k).
Local Notation P := (Z.of_nat (upperP k)).
Local Notation x := (lin3x05_guard.contact k).
Lemma edge_c d n T : 1<=d<=2000 -> 1<=n<=2000 -> Z.abs (d*T-n*4^P)<=100*P+100 -> (x<=T <-> d*mu*Ex*XR k a<=n*V).
Proof. exact (lin3exg_class.top_edge k a false K A0 W d n T). Qed.
Lemma bigP : 976<=P.
Proof using K. pose proof (lin3xe3_root.big_up k K). lia. Qed.
Lemma top_352 : 15*lin3exk_law.chargeR k<=352*4^P <-> 15*mu*Ex*XR k a<=88*V.
Proof.
 unfold lin3exk_law.chargeR,lin3e772_index.chargeAt. pose proof bigP as B.
 set (T:=(88*4^P-45*P-60)/15). pose proof (Z.div_mod (88*4^P-45*P-60) 15 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (88*4^P-45*P-60) 15 ltac:(lia)) as M. fold T in D.
 pose proof (edge_c 15 88 T ltac:(lia) ltac:(lia) ltac:(lia)) as E. lia.
Qed.
Lemma top_472 : 15*lin3exk_law.chargeR k<=472*4^P <-> 15*mu*Ex*XR k a<=118*V.
Proof.
 unfold lin3exk_law.chargeR,lin3e772_index.chargeAt. pose proof bigP as B.
 set (T:=(118*4^P-45*P-60)/15). pose proof (Z.div_mod (118*4^P-45*P-60) 15 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (118*4^P-45*P-60) 15 ltac:(lia)) as M. fold T in D.
 pose proof (edge_c 15 118 T ltac:(lia) ltac:(lia) ltac:(lia)) as E. lia.
Qed.
Theorem shorted_iff : lin3exk_law.shorted k <-> 88*V<15*mu*Ex*XR k a /\ 15*mu*Ex*XR k a<=118*V.
Proof.
 pose proof top_352 as E1. pose proof top_472 as E2. unfold lin3exk_law.shorted,lin3e774_residue.scale.
 set (c:=15*lin3exk_law.chargeR k) in *. lia.
Qed.
Theorem spent_of : 2*V<mu*Ex*XR k a -> 15*mu*Ex*XR k a<=88*V -> lin3exk_law.spent k.
Proof.
 intros L H. right. unfold lin3e774_residue.scale. split;[|exact (proj2 top_352 H)].
 pose proof bigP as B. pose proof (edge_c 1 2 (2*4^P) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
 replace (1*mu*Ex*XR k a) with (mu*Ex*XR k a) in E by ring.
 unfold lin3exk_law.chargeR,lin3e772_index.chargeAt. lia.
Qed.
Theorem route_of : 4*mu*Ex*XR k a<=23*V -> 1024*4^P*x+256*4^P+8<=5888*(4^P*4^P).
Proof.
 intro H. pose proof bigP as B. set (T:=(23*4^P-4)/4). pose proof (Z.div_mod (23*4^P-4) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (23*4^P-4) 4 ltac:(lia)) as M. fold T in D.
 pose proof (proj2 (edge_c 4 23 T ltac:(lia) ltac:(lia) ltac:(lia)) H) as E.
 assert (X0:8<=4^P). { replace P with (2+(P-2)) by lia. rewrite Z.pow_add_r by lia. assert (0<4^(P-2)) by (apply Z.pow_pos_nonneg;lia). lia. }
 assert (F:4*x+4<=23*4^P) by lia. pose proof (Z.mul_le_mono_nonneg_l _ _ (256*4^P) ltac:(lia) F) as G.
 replace (256*4^P*(4*x+4)) with (1024*4^P*x+1024*4^P) in G by ring. replace (256*4^P*(23*4^P)) with (5888*(4^P*4^P)) in G by ring. lia.
Qed.
End At.
(* the short band as a step, from the integer comparison *)
Theorem o2_short n U c a : let k:=level n in (7<=k)%nat -> 0<=a -> rwinx false (2^pK k) (XR k a) ->
 88*(lam1*2^32*2^pK k)<15*mu*Ex*XR k a -> 15*mu*Ex*XR k a<=118*(lam1*2^32*2^pK k) ->
 lin3e786_fields.atRoot n U c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3exk_root.shortBottom k U) dst.
Proof.
 intros k K A0 W L H At. exact (lin3exk_root.root_short n U c K (lin3exg_class.c_even k a false K A0 W) (proj2 (shorted_iff k a K A0 W) (conj L H)) At).
Qed.
