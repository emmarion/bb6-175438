From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e51_wakef lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e731_render lin3e93_sweep lin3f10_guard lin3f14_frozen lin3f23_read lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e105_skel lin3f10_guard lin3f23_read lin3e707_cost lin3f27_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
From L3 Require Import lin3b1_jump lin3e51_wakef lin3e131_foldw lin3e136_foldv lin3e731_render lin3f14_frozen lin3f23_read lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma p4_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Definition between P T (g:N) := (p4 P<=Z.of_N g<=64*p4 T)%Z.
Lemma wide_marker r T P j h q b s g :
 (1<=r)%Z -> 128<=P -> P<=T -> 64<=q<=limit P -> j<>KV ->
 margin r (p4 T) j h q b s -> between P T g ->
 exists d,vmk s g=Some d /\ margin r (p4 T) j h (S q) (rN g) d.
Proof.
 intros R L LT (Q & C) J H (A & B).
 pose proof (big_price _ L) as B0. pose proof (small_cost P q L C) as S0. pose proof (p4_le P T LT) as M.
 apply bank_marker with (b:=b);try assumption;try lia.
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma wide_train r T P j h gs :
 (1<=r)%Z -> 128<=P -> P<=T -> j<>KV -> Forall (between P T) gs ->
 forall q b s,64<=q -> q+length gs<=limit P -> margin r (p4 T) j h q b s ->
 exists d b',vtrain s gs=Some d /\ margin r (p4 T) j h (q+length gs) b' d.
Proof.
 intros R L LT J G. induction G as [|g gs X H IH];intros q b s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s,b. split;[reflexivity|exact F].
 - destruct (wide_marker r T P j h q b s g R L LT ltac:(lia) J F X) as (a & E & V).
   destruct (IH (S q) (rN g) a ltac:(lia) ltac:(lia) V) as (d & b' & E2 & V2).
   exists d,b'. cbn [vtrain]. rewrite E. split;[exact E2|].
   replace (q+S (length gs)) with (S q+length gs) by lia. exact V2.
Qed.
Lemma six_between P T : 128<=P -> P<=T -> between P T (sixGap P).
Proof.
 intros L LT. pose proof (p4_le P T LT) as M. unfold between,sixGap.
 pose proof (proj2 (six_bound P P (le_n _))) as U.
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 rewrite N2Z.inj_mul,LpF_eq in U. change (Z.of_N 6) with 6%Z in U.
 pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (big_price P L). lia.
Qed.
Lemma wide_six r T P j h q b s :
 (1<=r)%Z -> 128<=P -> P<=T -> j<>KV -> 64<=q -> q+P+1<=limit P ->
 margin r (p4 T) j h q b s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ margin r (p4 T) j h (q+P+1) 2 d.
Proof.
 intros R L LT J Q U H.
 destruct (wide_marker r T P j h q b s _ R L LT ltac:(lia) J H (six_between P T L LT)) as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. fold (sixGap P) in E.
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 pose proof (limit_mono P T LT) as LM.
 exact (scale_six r T j h P R ltac:(lia) J LT (S q) a ltac:(lia) ltac:(lia) V).
Qed.
Lemma wide_frozen r X q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> (c=1 \/ c=3) -> margin r X KE 1 q c s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X KE 0 (S q) 0 a.
Proof.
 intros R0 X1 Q A B Chk [->| ->] H.
 - exact (frozen_one r X 1 q p s g R0 X1 Q A B Chk H).
 - exact (frozen_e r X 1 q p s g R0 X1 Q A B Chk H).
Qed.
Lemma staged_pair r P q b s y g :
 let p:=2*P+3 in
 rOK r -> rOK (r+2) -> 128<=P -> P+40<=q -> q+3*P+12<=limit P ->
 between P (2*P+6) y -> (rN y=1 \/ rN y=3) -> bchk p g=true -> between P (Pnx P) (g-bneed p) ->
 margin r (p4 P) K1 0 q b s ->
 exists a e,vobj s (OA (sixGap P::dtsN P) y)=Some a /\ vitemV a (Bword P g)=Some e /\
  margin (r+2) (p4 (Pnx P)) K1 0 (q+3*P+9) (rN (g-bneed p)) e.
Proof.
 intros p R0 R2 L Q U (Ya & Yb) Yr Chk (Wa & Wb) H.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 assert (R1':(1<=r)%Z) by (unfold rOK in R0;lia).
 set (M:=2*P+6).
 destruct (wide_six r P P K1 0 q b s R1' L (le_n _) ltac:(discriminate) ltac:(lia) ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any r (p4 P) M K1 0 (q+P+1) 2 a R0 (p4_nonneg P) ltac:(unfold M;lia) Va) as Va1.
 pose proof (limit_mono P M ltac:(unfold M;lia)) as LM.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in U;lia)) as S0.
 pose proof (p4_le P M ltac:(unfold M;lia)) as M0. pose proof (big_price P L) as B0.
 destruct (bank_end (r+1) (p4 M) K1 0 (q+P+1) a y KE 1 (2+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) Va1 ltac:(lia) Yb eq_refl) as (d & O & F).
 assert (L1:limit P<=limit (2*P+1)) by (apply limit_mono;lia).
 destruct (upper_room P (2+(q+P+1)) L ltac:(lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 pose proof (p4_le (2*P+4) M ltac:(unfold M;lia)) as M4.
 pose proof (big_price M ltac:(unfold M;lia)) as X1.
 destruct (wide_frozen (r+1) (p4 M) (2+(q+P+1)) p d g (rN y) R1 X1 ltac:(lia) Rm ltac:(lia) Chk Yr F)
   as (a2 & Eq & Pw' & Bw & Next).
 destruct (units_from (r+1) M 0 (S (2+(q+P+1))) 0 a2 p R1 ltac:(unfold M;lia) ltac:(unfold p,M;lia) ltac:(lia)
   ltac:(unfold p;lia) ltac:(left;reflexivity) Next) as (d2 & V & Last).
 pose proof (lift_any (r+1) (p4 M) (Pnx P) KE 0 (S (2+(q+P+1))+p) 2 d2 R1 ltac:(lia)
   ltac:(unfold Pnx,p;lia) Last) as Last2.
 replace (r+1+1)%Z with (r+2)%Z in Last2 by lia.
 pose proof (small_cost P (S (2+(q+P+1))+p) L ltac:(unfold limit in U;unfold p;lia)) as S1.
 destruct (end_false (r+2)%Z (p4 (Pnx P)) 0 (S (2+(q+P+1))+p) d2 (g-bneed p)%N R2
   (big_price (Pnx P) ltac:(unfold Pnx;lia)) ltac:(lia) ltac:(lia) Last2) as (e & O2 & End).
 exists d,e. split;[cbn [vobj];rewrite Tr;exact O|]. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O2.
 - replace (q+3*P+9) with (S (2+(q+P+1))+p+2) by (unfold p;lia). exact End.
Qed.
Lemma trailRuns_cat a : forall b R,trailRuns (a++b) R=trailRuns a (trailRuns b R).
Proof. induction a as [|g a IH];intros b R;[reflexivity|]. cbn [app trailRuns]. rewrite IH. reflexivity. Qed.
