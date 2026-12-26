From L3 Require lin3e549_second lin3e547_product lin3e302_pure lin3e223_place lin3e83_law lin3e653_find lin3e671_law lin3h68_root lin3e35_kap lin3exg_edge lin3exd_stop lin3e573_order lin3e555_order lin3w11_rows lin3xt8_lead.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e38_lvl lin3w11_mass lin3exv_law lin3exv_rows lin3xt8_lead.
Local Open Scope Z_scope.
Local Opaque lamT.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xt8_root (stage LINKS).  THE ONE NUMBER IS Y(k) / 2^pK(k).
     root_closed : basePrice k against its lead term rootL k, and rootL k * 4^upperP k = c0 * startMass k * topA k 0      EXACT
     base_lead   : basePrice k <= rootL k <= (1 + 1/(64 4^upperP k - 1)) basePrice k
     rows_number : with w = 2^pK k, Y = Yq k 20 5 (= 2^50 1479 1021^3 (87 + 30 4^k)), for every row j:
                   massL k j * 2^32 w  lies in  c0 Ex Y piR j topA k j * [ (64 X_r - 1)/(64 X_r) , (w+1)/w ]
     value_number: the value of row j at any date and marker, the same with the gain and the defect dfL/dnL of lin3xt8_lead.
   So every row test of level k reads ONE rational Y(k)/2^pK(k) (NT's x_k = pK - log2(87+30 4^k) up to a constant), the gain, and k-free integers.
     line_root_mass, line_root_date : the LINE's root is the regular root with its limit multiplied by 16336, exactly. *)
Local Notation basePrice := lin3e549_second.basePrice.
Local Notation startMass := lin3e547_product.startMass.
Local Notation upperP := lin3e223_place.upperP.
Local Notation pK := lin3e83_law.pK.
Local Notation Yq := lin3e83_law.Yq.
Local Notation Ex := lin3exg_edge.Ex.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation valueAt := lin3e573_order.valueAt.
Definition XR (k:nat) : Z := 4^Z.of_nat (upperP k).
Definition rootL (k:nat) : Z := let l:=lamT 0 in Sp l*(muL l^3*(l^2*(Hl l (XR k)*startMass k))).
Definition c0 : Z := let l:=lamT 0 in 4*Sp l*muL l^3*l^2*(mm l-1).
Lemma XR_pos k : 0<XR k. Proof. unfold XR. apply Z.pow_pos_nonneg;lia. Qed.
Lemma XL0 k : XL k 0=65536*XR k^4. Proof. unfold XL,XR. exact (size_S k 1). Qed.
Lemma base_form k : basePrice k=Sp (lamT 0)*(muL (lamT 0)^3*(lamT 0^2*(Gr (lamT 0) (XR k)*startMass k))).
Proof.
 unfold lin3e549_second.basePrice. rewrite factor_form. change lam2 with (lamT 0). unfold XR.
 generalize (Sp (lamT 0)) (muL (lamT 0)) (lamT 0^2) (Gr (lamT 0) (4^Z.of_nat (upperP k))) (startMass k). intros. ring.
Qed.
Theorem root_closed k : rootL k*XR k=c0*startMass k*topA k 0.
Proof.
 unfold rootL,c0,topA. rewrite XL0,(lam_S 0). unfold Hl. cbv zeta. generalize (lamT 0) (XR k) (startMass k). intros l X s. ring.
Qed.
Lemma start_pos k : (7<=k)%nat -> 0<startMass k.
Proof.
 intro K. destruct (lin3exg_edge.start_two k K) as (F & E & F1 & _). rewrite E,lin3exd_stop.Yq_closed.
 assert (0<2^pK k) by (apply Z.pow_pos_nonneg;[lia|pose proof (lin3exd_stop.pK_closed k ltac:(lia));assert (1<=4^Z.of_nat k) by (apply (Z.pow_le_mono_r 4 0);lia);lia]).
 assert (0<Ex*(2^pK k)^15) by (apply Z.mul_pos_pos;[reflexivity|apply Z.pow_pos_nonneg;lia]).
 assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia). apply Z.mul_pos_pos;[|lia]. apply Z.mul_pos_pos;[reflexivity|]. lia.
Qed.
Theorem base_lead k : (7<=k)%nat -> basePrice k<=rootL k /\ (64*XR k-1)*rootL k<=64*XR k*basePrice k.
Proof.
 intro K. rewrite base_form. unfold rootL. cbv zeta. pose proof (lam_big 0) as L. pose proof (start_pos k K) as S0.
 assert (MX:mm (lamT 0)<=XR k).
 { pose proof (mm_small k 0 K) as M. unfold XR. change (upperP k) with (PL k 1). rewrite (size_S k 0).
   assert (P:1<=4^Z.of_nat (PL k 0)) by (apply (Z.pow_le_mono_r 4 0);lia). pose proof (pow4_ge _ P). lia. }
 pose proof (gr_up _ _ L MX) as G1. pose proof (gr_low _ _ 0 0 0 0 L MX ltac:(ring)) as G2.
 assert (G2':(64*XR k-1)*Hl (lamT 0) (XR k)<=64*XR k*Gr (lamT 0) (XR k)).
 { unfold Hl. pose proof (XR_pos k). replace ((64*XR k-1)*((mm (lamT 0)*mm (lamT 0)-1)*((mm (lamT 0)-1)*(262144*XR k^3))))
    with (64*XR k*((mm (lamT 0)*mm (lamT 0)-1)*((mm (lamT 0)-1)*(262144*XR k^3-4096*XR k^2)))) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 change ((mm (lamT 0)*mm (lamT 0)-1)*((mm (lamT 0)-1)*(262144*XR k^3))) with (Hl (lamT 0) (XR k)) in G1.
 pose proof (sp_pos _ (lam_ge2 0)) as S1. assert (U:0<muL (lamT 0)^3*lamT 0^2) by (pose proof (lam_ge2 0);apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;unfold muL;lia).
 pose proof (XR_pos k) as X0. clear MX G2 L.
 revert G1 G2' S1 U S0 X0. generalize (startMass k) (Gr (lamT 0) (XR k)) (Hl (lamT 0) (XR k)) (Sp (lamT 0)) (muL (lamT 0)^3) (lamT 0^2).
 intros s g h a b c. generalize (XR k). intros X G1 G2' S1 U S0 X0. split.
 - replace (a*(b*(c*(g*s)))) with (a*(b*c)*s*g) by ring. replace (a*(b*(c*(h*s)))) with (a*(b*c)*s*h) by ring. apply Z.mul_le_mono_nonneg_l;[|exact G1]. nia.
 - replace ((64*X-1)*(a*(b*(c*(h*s))))) with (a*(b*c)*s*((64*X-1)*h)) by ring. replace (64*X*(a*(b*(c*(g*s))))) with (a*(b*c)*s*(64*X*g)) by ring.
   apply Z.mul_le_mono_nonneg_l;[nia|exact G2'].
Qed.
Lemma w_pos k : (7<=k)%nat -> 0<2^pK k.
Proof. intro K. apply Z.pow_pos_nonneg;[lia|]. pose proof (lin3exf_size.p_big k K). lia. Qed.
Lemma piR_pos j : 0<piR j.
Proof.
 induction j as [|j IH];cbn [piR];[lia|]. apply Z.mul_pos_pos;[|exact IH]. unfold stepR. pose proof (lam_big (S j)) as L. change (2^20) with 1048576 in L.
 pose proof (proj1 (mm_big _ (lam_big (S j)))) as M. change (2^41) with 2199023255552 in M. set (m:=mm (lamT (S j))) in *. clearbody m.
 assert (0<m^3) by (apply Z.pow_pos_nonneg;lia). assert (0<m*m-1) by nia. nia.
Qed.
Lemma c0_pos : 0<c0.
Proof.
 unfold c0. cbv zeta. pose proof (lam_big 0) as L. change (2^20) with 1048576 in L. pose proof (proj1 (mm_big _ (lam_big 0))) as M. change (2^41) with 2199023255552 in M. pose proof (sp_pos _ (lam_ge2 0)) as S0.
 assert (A:0<muL (lamT 0)^3) by (apply Z.pow_pos_nonneg;unfold muL;lia). assert (B:0<lamT 0^2) by (apply Z.pow_pos_nonneg;lia).
 revert M S0 A B. generalize (Sp (lamT 0)) (muL (lamT 0)^3) (lamT 0^2) (mm (lamT 0)). intros m s a b M S0 A B.
 apply Z.mul_pos_pos;[|lia]. apply Z.mul_pos_pos;[|lia]. apply Z.mul_pos_pos;[|lia]. lia.
Qed.
(* ---- every row's lead mass from Y / w *)
Theorem rows_number k j : (7<=k)%nat -> let w:=2^pK k in let Y:=Yq k 20 5 in
 massL k j*(2^32*w^2)<=c0*Ex*Y*(w+1)*piR j*topA k j /\
 c0*Ex*Y*(64*XR k-1)*piR j*topA k j<=massL k j*(2^32*w)*(64*XR k).
Proof.
 intros K. cbv zeta. pose proof (lead_closed k j) as E1. pose proof (root_closed k) as E2. destruct (base_lead k K) as (B1 & B2).
 destruct (lin3exg_edge.start_two k K) as (F & SF & F1 & F2). pose proof (lin3exg_edge.four_p k) as XP. change (4^Z.of_nat (upperP k)) with (XR k) in XP.
 pose proof (topA_pos k 0) as T0. pose proof (topA_pos k j) as Tj. pose proof (piR_pos j) as P0. pose proof (w_pos k K) as W0. pose proof c0_pos as C0. pose proof (XR_pos k) as X0.
 assert (Y0:0<Yq k 20 5) by (rewrite lin3exd_stop.Yq_closed;assert (0<4^Z.of_nat k) by (apply Z.pow_pos_nonneg;lia);lia).
 assert (Ex0:0<Ex) by reflexivity.
 rewrite SF in E2. clear SF.
 revert E1 E2 B1 B2 F1 F2 XP T0 Tj P0 W0 C0 X0 Y0 Ex0.
 generalize (basePrice k) (massL k j) (rootL k) (XR k) (topA k 0) (topA k j) (piR j) c0 (2^pK k) (Yq k 20 5) Ex.
 intros bp mL rL X T Tj' P c w Y e E1 E2 B1 B2 F1 F2 XP T0 Tj P0 W0 C0 X0 Y0 Ex0.
 assert (Ew:0<w^14) by (apply Z.pow_pos_nonneg;lia). assert (W15:w^15=w*w^14) by ring. assert (W16:w^16=w*w*w^14) by ring.
 split.
 - assert (A:mL*T*X<=c*(Y*F)*T*P*Tj').
   { rewrite E1. replace (bp*P*Tj'*X) with (P*Tj'*X*bp) by ring. replace (c*(Y*F)*T*P*Tj') with (P*Tj'*(rL*X)) by (rewrite E2;ring). replace (P*Tj'*(rL*X)) with (P*Tj'*X*rL) by ring.
     apply Z.mul_le_mono_nonneg_l;[nia|exact B1]. }
   assert (B:c*(Y*F)*T*P*Tj'<=c*(Y*(e*w^14*(w+1)))*T*P*Tj').
   { replace (c*(Y*F)*T*P*Tj') with ((c*Y*T*P*Tj')*F) by ring. replace (c*(Y*(e*w^14*(w+1)))*T*P*Tj') with ((c*Y*T*P*Tj')*(e*w^14*(w+1))) by ring.
     apply Z.mul_le_mono_nonneg_l;[nia|]. rewrite W15 in F2. lia. }
   rewrite XP,W16 in A. assert (C:(mL*(2^32*w^2))*(T*w^14)<=(c*e*Y*(w+1)*P*Tj')*(T*w^14)) by (refine (Z.le_trans _ _ _ (Z.le_trans _ _ _ _ A) _);[apply Z.eq_le_incl;ring|refine (Z.le_trans _ _ _ B _);apply Z.eq_le_incl;ring]).
   apply Z.mul_le_mono_pos_r in C;[exact C|nia].
 - assert (A:(64*X-1)*(c*(Y*F)*T)*P*Tj'<=64*X*X*(mL*T)).
   { rewrite <-E2,E1. replace ((64*X-1)*(rL*X)*P*Tj') with (X*P*Tj'*((64*X-1)*rL)) by ring. replace (64*X*X*(bp*P*Tj')) with (X*P*Tj'*(64*X*bp)) by ring.
     apply Z.mul_le_mono_nonneg_l;[nia|exact B2]. }
   assert (B:(64*X-1)*(c*(Y*(e*w^15))*T)*P*Tj'<=(64*X-1)*(c*(Y*F)*T)*P*Tj').
   { replace ((64*X-1)*(c*(Y*(e*w^15))*T)*P*Tj') with (((64*X-1)*c*Y*T*P*Tj')*(e*w^15)) by ring. replace ((64*X-1)*(c*(Y*F)*T)*P*Tj') with (((64*X-1)*c*Y*T*P*Tj')*F) by ring.
     apply Z.mul_le_mono_nonneg_l;[|exact F1]. assert (0<=64*X-1) by lia. nia. }
   assert (C:(c*e*Y*(64*X-1)*P*Tj')*(T*w^15)<=(mL*(2^32*w)*(64*X))*(T*w^15)).
   { refine (Z.le_trans _ _ _ (Z.le_trans _ _ _ _ (Z.le_trans _ _ _ B A)) _);[apply Z.eq_le_incl;ring|]. rewrite XP,W15. apply Z.eq_le_incl. ring. }
   apply Z.mul_le_mono_pos_r in C;[exact C|nia].
Qed.
(* ---- the value of row j at any date u and marker i *)
Theorem value_number k j d r u i : (7<=k)%nat -> lin3w11_rows.isRow k j d r -> (i<=u)%nat ->
 let w:=2^pK k in let Y:=Yq k 20 5 in let g:=gainAt (lamT (S j)) u i in let V:=(lamT (S j)-1)*valueAt d r u i+kapT k (S j) in
 V*(2^32*w^2)<=g*(c0*Ex*Y*(w+1)*piR j*topA k j) /\
 g*(c0*Ex*Y*(64*XR k-1)*piR j*topA k j)*dfL k j<=V*(2^32*w)*(64*XR k)*dnL k j.
Proof.
 intros K R I. cbv zeta. pose proof (row_mass_at k j d r u i R I) as E. destruct (mass_lead k j K) as ((P & U) & D). destruct (rows_number k j K) as (N1 & N2). cbv zeta in N1,N2.
 pose proof (lin3w11_rows.gain_nn (lamT (S j)) u i (lam_ge2 _)) as g0. pose proof (w_pos k K) as W0. pose proof (XR_pos k) as X0.
 assert (dfp:0<=dfL k j). { clear. induction j as [|j IH];cbn [dfL];[lia|]. pose proof (XL_pos k j). nia. }
 rewrite E. clear E. revert N1 N2 W0 X0 U D P g0 dfp.
 generalize (gainAt (lamT (S j)) u i) (c0*Ex*Yq k 20 5) (massL k j) (massR k j) (2^pK k) (XR k) (piR j) (topA k j) (dfL k j) (dnL k j).
 intros g c mL mR w X P T f n N1 N2 W0 X0 U D P0 g0 dfp.
 split.
 - apply Z.le_trans with (g*(mL*(2^32*w^2))).
   + replace (g*mR*(2^32*w^2)) with (g*(mR*(2^32*w^2))) by ring. apply Z.mul_le_mono_nonneg_l;[exact g0|]. apply Z.mul_le_mono_nonneg_r;[|exact U]. assert (0<w^2) by nia. lia.
   + apply Z.mul_le_mono_nonneg_l;[exact g0|]. refine (Z.le_trans _ _ _ N1 (Z.eq_le_incl _ _ _)). ring.
 - apply Z.le_trans with (g*(mL*(2^32*w)*(64*X))*f).
   + apply Z.mul_le_mono_nonneg_r;[exact dfp|]. apply Z.mul_le_mono_nonneg_l;[exact g0|]. refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) N2). ring.
   + replace (g*(mL*(2^32*w)*(64*X))*f) with (g*(2^32*w)*(64*X)*(mL*f)) by ring.
     replace (g*mR*(2^32*w)*(64*X)*n) with (g*(2^32*w)*(64*X)*(mR*n)) by ring.
     apply Z.mul_le_mono_nonneg_l;[|exact D]. assert (0<=g*(2^32*w)) by nia. nia.
Qed.
(* ---- the line's root *)
Theorem line_root_mass k : (6<=k)%nat -> 16336*lin3h68_root.startMassL true k=startMass k.
Proof. intro K. rewrite (lin3h68_root.mass_scale true k K). reflexivity. Qed.
Lemma boundary_ext f g : (forall i,f i=g i) -> forall m,lin3e653_find.boundary_at f m=lin3e653_find.boundary_at g m.
Proof. intros H m. induction m as [|m IH];[reflexivity|]. cbn [lin3e653_find.boundary_at]. rewrite IH,H. reflexivity. Qed.
Theorem line_root_date k : (6<=k)%nat ->
 lin3h68_root.rootDateL true k=lin3e653_find.boundary_at (fun u=>(lin3e547_product.increase u*startMass k<=?16336*lin3e547_product.limitMass k)%Z) (S (lin3e35_kap.P0K k)).
Proof.
 intro K. unfold lin3h68_root.rootDateL. apply boundary_ext. intro u. rewrite <-(line_root_mass k K).
 destruct (Z.leb_spec (lin3e547_product.increase u*lin3h68_root.startMassL true k) (lin3e547_product.limitMass k)) as [A|A];
 destruct (Z.leb_spec (lin3e547_product.increase u*(16336*lin3h68_root.startMassL true k)) (16336*lin3e547_product.limitMass k)) as [B|B];try reflexivity;lia.
Qed.
(* the regular root, in the same form, for comparison *)
Theorem root_date_form k : lin3e671_law.rootDate k=lin3e653_find.boundary_at (fun u=>(lin3e547_product.increase u*startMass k<=?lin3e547_product.limitMass k)%Z) (S (lin3e35_kap.P0K k)).
Proof. reflexivity. Qed.
